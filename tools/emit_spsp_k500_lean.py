#!/usr/bin/env python3
"""
emit_spsp_k500_lean.py: Generates the pure-kernel Lean v4.37.1 verification package
for the 4,584-digit (15,227-bit) K=500 Strong Carmichael Pseudoprime record.

Pipeline:
  1. Parses spsp_500_record.txt and p{1,2,3}_cert.txt.primo (88 + 97 + 90 = 275 ECPP steps).
  2. Reconstructs exact cm-0.4.4 Primo Format 4 projective Weierstrass curves and points.
  3. Runs 3 parallel ./ecpp_gmp_prep C/GMP workers to verify all 275 steps and compute
     exact Bézout inverse witnesses (invDisc, invQz).
  4. Emits cost-balanced parallel step shards (SPSP500Verify/Steps/P{1,2,3}_Part_*.lean),
     factor primality assemblers (SPSP500Verify/P{1,2,3}Cert.lean), record constants
     (SPSP500Verify/RecordConstants.lean), 10 parallel Euler quadratic-root witness chunks
     (SPSP500Verify/Euler/Chunk_{01..10}.lean), and the top-level Strong Carmichael
     certificate module (SPSP500Verify/StrongCarmichaelCert.lean).
"""

from __future__ import annotations

import concurrent.futures
import math
import re
import subprocess
import sys
import time
from pathlib import Path

sys.set_int_max_str_digits(30000)

import argparse

TOOLS_DIR = Path(__file__).resolve().parent
LEAN_DIR = TOOLS_DIR.parent
PKG_DIR = LEAN_DIR / "SPSP500Verify"
STEPS_DIR = PKG_DIR / "Steps"
EULER_DIR = PKG_DIR / "Euler"
BASE_DIR = LEAN_DIR.parent

EXPECTED_BASES = {
    1: 624267109020031,
    2: 18854809243219,
    3: 17402616680543,
}


def parse_signed_hex(s: str) -> int:
    s = s.strip()
    if s.startswith("-"):
        return -int(s[1:], 16)
    return int(s, 16)


def parse_record_file(path: Path) -> dict[str, int]:
    text = path.read_text(encoding="utf-8")
    out: dict[str, int] = {}
    for k in ("p1", "p2", "p3", "n"):
        m = re.search(rf"^{k}\s*=\s*([0-9]+)", text, re.M)
        if not m:
            raise ValueError(f"Missing {k} in {path}")
        out[k] = int(m.group(1))
    return out


def parse_primo_cert(path: Path, expected_n: int, expected_base: int, tag: str) -> list[dict]:
    text = path.read_text(encoding="utf-8")
    sections: dict[str, dict[str, str]] = {}
    cur_sec = None
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith(";"):
            continue
        if line.startswith("[") and line.endswith("]"):
            cur_sec = line[1:-1].strip()
            sections[cur_sec] = {}
        elif cur_sec is not None and "=" in line:
            k, v = line.split("=", 1)
            sections[cur_sec][k.strip()] = v.strip()

    header = sections["PRIMO - Primality Certificate"]
    assert int(header["Format"]) == 4, f"{path}: expected Format=4"
    test_count = int(header["TestCount"])

    cand_n = parse_signed_hex(sections["Candidate"]["N"])
    assert cand_n == expected_n, f"{path}: candidate N mismatch"

    steps = []
    cur_n = cand_n
    for idx in range(1, test_count + 1):
        kv = sections[str(idx)]
        S = parse_signed_hex(kv["S"])
        W = parse_signed_hex(kv["W"])
        T = parse_signed_hex(kv["T"]) % cur_n
        assert S >= 1
        M = cur_n + 1 - W
        Q, rem = divmod(M, S)
        assert rem == 0, f"{tag} step {idx}: S does not divide M"

        if "J" in kv:
            J = parse_signed_hex(kv["J"]) % cur_n
            mj = (1728 - J) % cur_n
            a0 = (3 * J * mj) % cur_n
            b0 = (2 * J * mj * mj) % cur_n
        else:
            a0 = parse_signed_hex(kv["A"]) % cur_n
            b0 = parse_signed_hex(kv["B"]) % cur_n

        L = (pow(T, 3, cur_n) + a0 * T + b0) % cur_n
        if L == 0:
            A, B, X, Y = a0, b0, T, 0
        else:
            L2 = (L * L) % cur_n
            L3 = (L2 * L) % cur_n
            A = (a0 * L2) % cur_n
            B = (b0 * L3) % cur_n
            X = (T * L) % cur_n
            Y = L2

        r = math.isqrt(math.isqrt(cur_n)) + 1
        while r * r * r * r < cur_n + 1:
            r += 1
        assert cur_n + 1 <= r * r * r * r, f"{tag} step {idx}: r^4 bound failed"
        assert (r + 1) * (r + 1) + 1 <= Q, f"{tag} step {idx}: Hasse-Weil Q bound failed"

        steps.append(
            {
                "id": f"{tag}_{idx:02d}",
                "idx": idx,
                "n": cur_n,
                "a": A,
                "b": B,
                "m": M,
                "q": Q,
                "x": X,
                "y": Y,
                "r": r,
                "bits": cur_n.bit_length(),
            }
        )
        cur_n = Q

    assert cur_n == expected_base, f"{tag}: final base {cur_n} != expected {expected_base}"
    return steps


def run_gmp_prep(tag: str, steps: list[dict]) -> list[dict]:
    prep_bin = TOOLS_DIR / "ecpp_gmp_prep"
    lines = [
        f"{st['id']} 0x{st['n']:x} 0x{st['a']:x} 0x{st['b']:x} "
        f"0x{st['m']:x} 0x{st['q']:x} 0x{st['x']:x} 0x{st['y']:x}"
        for st in steps
    ]
    payload = "\n".join(lines) + "\n"
    t0 = time.time()
    proc = subprocess.run(
        [str(prep_bin)],
        input=payload,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"ecpp_gmp_prep failed on {tag}:\n{proc.stderr}")

    out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    assert len(out_lines) == len(steps), f"{tag}: expected {len(steps)} output lines, got {len(out_lines)}"
    for st, ln in zip(steps, out_lines):
        tok_id, inv_disc_s, inv_qz_s = ln.split()
        assert tok_id == st["id"]
        inv_disc = int(inv_disc_s, 16)
        inv_qz = int(inv_qz_s, 16)
        disc = (4 * pow(st["a"], 3, st["n"]) + 27 * pow(st["b"], 2, st["n"])) % st["n"]
        assert (disc * inv_disc) % st["n"] == 1, f"{tok_id}: invDisc check failed"
        st["invDisc"] = inv_disc
        st["invQz"] = inv_qz
    print(f"  [OK] {tag}: {len(steps)} ECPP steps verified & witnesses computed in {time.time() - t0:.2f}s")
    return steps


def partition_steps(steps: list[dict], target_shards: int = 12) -> list[list[dict]]:
    weights = [max(1.0, (st["bits"] / 1000.0) ** 2.6) for st in steps]
    total_w = sum(weights)
    cap = total_w / target_shards
    shards: list[list[dict]] = []
    cur: list[dict] = []
    cur_w = 0.0
    rem_w = total_w
    for i, (st, w) in enumerate(zip(steps, weights)):
        rem_steps = len(steps) - i
        rem_shards = target_shards - len(shards)
        if cur and rem_shards > 1 and (cur_w + w > cap * 1.12 or rem_steps < rem_shards):
            shards.append(cur)
            cur = []
            cur_w = 0.0
            cap = max(0.01, rem_w / max(1, target_shards - len(shards)))
        cur.append(st)
        cur_w += w
        rem_w -= w
    if cur:
        shards.append(cur)
    return shards


def jacobi(a: int, n: int) -> int:
    a %= n
    t = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                t = -t
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def primes_up_to(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i, ok in enumerate(sieve) if ok]


def emit_step_shards(idx: int, steps: list[dict]) -> list[str]:
    shards = partition_steps(steps, target_shards=12)
    part_names: list[str] = []
    for s_idx, shard in enumerate(shards, start=1):
        mod_short = f"P{idx}_Part_{s_idx:02d}"
        thm_part = f"p{idx}_part_{s_idx:02d}"
        part_names.append((mod_short, thm_part))
        n_start = shard[0]["n"]
        n_end = shard[-1]["q"]

        buf = [
            f"/- Auto-generated ECPP step shard {mod_short} ({len(shard)} steps: "
            f"{shard[0]['idx']}..{shard[-1]['idx']}, {shard[0]['bits']}..{shard[-1]['bits']} bits). -/",
            "import SPSP500Verify.Core",
            "",
            "namespace SPSP500Verify",
            "",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            "",
        ]
        step_thms = []
        for st in shard:
            st_thm = f"p{idx}_step_{st['idx']:02d}"
            step_thms.append(st_thm)
            buf.append(
                f"theorem {st_thm} :\n"
                f"    checkECPPStepFast\n"
                f"      0x{st['n']:x}\n"
                f"      0x{st['a']:x}\n"
                f"      0x{st['b']:x}\n"
                f"      0x{st['m']:x}\n"
                f"      0x{st['q']:x}\n"
                f"      0x{st['x']:x}\n"
                f"      0x{st['y']:x}\n"
                f"      0x{st['r']:x}\n"
                f"      0x{st['invDisc']:x}\n"
                f"      0x{st['invQz']:x} = true := by\n"
                f"  decide\n"
            )

        chain_expr = f"VerifiedECPPSteps.refl 0x{n_end:x}"
        for st_thm in reversed(step_thms):
            chain_expr = f"VerifiedECPPSteps.cons {st_thm} (\n    {chain_expr})"

        buf.append(
            f"theorem {thm_part} : VerifiedECPPSteps 0x{n_start:x} 0x{n_end:x} :=\n"
            f"  {chain_expr}\n"
        )
        buf.append("end SPSP500Verify\n")
        (STEPS_DIR / f"{mod_short}.lean").write_text("\n".join(buf), encoding="utf-8")

    # Emit P{idx}Cert.lean
    imports = [
        "import SPSP500Verify.Core",
        "import SPSP500Verify.RecordConstants",
    ] + [f"import SPSP500Verify.Steps.{m}" for m, _ in part_names]

    trans_expr = part_names[-1][1]
    for _, thm_part in reversed(part_names[:-1]):
        trans_expr = f"verifiedECPPSteps_trans {thm_part} (\n  {trans_expr})"

    cert_buf = [
        f"/- Full {len(steps)}-step ECPP certificate assembly for p{idx}Val ({steps[0]['bits']} bits). -/",
        *imports,
        "",
        "namespace SPSP500Verify",
        "",
        f"theorem p{idx}_verified_steps : VerifiedECPPSteps p{idx}Val p{idx}BasePrime :=",
        f"  {trans_expr}",
        "",
        f"theorem p{idx}_prime (hhw : HasseWeilReduction) : IsPrime p{idx}Val :=",
        f"  prime_of_verifiedECPPSteps hhw p{idx}_verified_steps prime_base_p{idx}",
        "",
        "end SPSP500Verify",
        "",
    ]
    (PKG_DIR / f"P{idx}Cert.lean").write_text("\n".join(cert_buf), encoding="utf-8")
    return [m for m, _ in part_names]


def resolve_cert(record_dir: Path, name: str) -> Path:
    for cand in (record_dir / name, record_dir / "certs" / name):
        if cand.exists():
            return cand
    raise FileNotFoundError(f"Could not find {name} in {record_dir} or {record_dir / 'certs'}")


def main() -> int:
    ap = argparse.ArgumentParser(description="Regenerate Lean v4.37.1 shards from Primo Format 4 certificates.")
    ap.add_argument("--record-dir", type=Path, default=BASE_DIR,
                    help="Directory containing spsp_500_record.txt and p{1,2,3}_cert.txt.primo (or certs/ subdir).")
    args = ap.parse_args()
    rec_dir = args.record_dir.resolve()
    t0 = time.time()
    STEPS_DIR.mkdir(parents=True, exist_ok=True)
    EULER_DIR.mkdir(parents=True, exist_ok=True)

    # Clean stale generated shards if any
    for old in STEPS_DIR.glob("*.lean"):
        old.unlink()
    for old in EULER_DIR.glob("*.lean"):
        old.unlink()

    rec = parse_record_file(rec_dir / "spsp_500_record.txt")
    p1, p2, p3, n = rec["p1"], rec["p2"], rec["p3"], rec["n"]
    assert p1 * p2 * p3 == n
    assert p2 - 1 == 5 * (p1 - 1) and p3 - 1 == 29 * (p1 - 1)

    print("==> 1. Parsing Primo Format 4 certificates")
    s1 = parse_primo_cert(resolve_cert(rec_dir, "p1_cert.txt.primo"), p1, EXPECTED_BASES[1], "p1")
    s2 = parse_primo_cert(resolve_cert(rec_dir, "p2_cert.txt.primo"), p2, EXPECTED_BASES[2], "p2")
    s3 = parse_primo_cert(resolve_cert(rec_dir, "p3_cert.txt.primo"), p3, EXPECTED_BASES[3], "p3")

    print("==> 2. Computing & verifying 275 ECPP Bézout witnesses in 3-way parallel GMP")
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        f1 = pool.submit(run_gmp_prep, "p1", s1)
        f2 = pool.submit(run_gmp_prep, "p2", s2)
        f3 = pool.submit(run_gmp_prep, "p3", s3)
        s1, s2, s3 = f1.result(), f2.result(), f3.result()

    print("==> 3. Emitting ECPP step shards and factor primality modules")
    m1_list = emit_step_shards(1, s1)
    m2_list = emit_step_shards(2, s2)
    m3_list = emit_step_shards(3, s3)
    print(f"  [OK] Emitted {len(m1_list) + len(m2_list) + len(m3_list)} balanced ECPP shards")

    print("==> 4. Computing 500 Euler quadratic-root witnesses + q=3581 disagreement witness")
    d = (n - 1) // 2
    assert (n - 1) == 2 * d and d % 2 == 1
    h1, h2, h3 = (p1 - 1) // 2, (p2 - 1) // 2, (p3 - 1) // 2
    assert h1 % 2 == 1 and h2 % 2 == 1 and h3 % 2 == 1
    m1, r1_rem = divmod(d - h1, p1 - 1)
    m2, r2_rem = divmod(d - h2, p2 - 1)
    m3, r3_rem = divmod(d - h3, p3 - 1)
    assert r1_rem == 0 and r2_rem == 0 and r3_rem == 0
    k1, kr1 = divmod(n - 1, p1 - 1)
    k2, kr2 = divmod(n - 1, p2 - 1)
    k3, kr3 = divmod(n - 1, p3 - 1)
    assert kr1 == 0 and kr2 == 0 and kr3 == 0

    all_primes = primes_up_to(3600)
    first500 = all_primes[:500]
    assert len(first500) == 500 and first500[0] == 2 and first500[-1] == 3571
    assert all_primes[500] == 3581

    exp1, exp2, exp3 = (p1 + 1) // 4, (p2 + 1) // 4, (p3 + 1) // 4
    euler_bin = TOOLS_DIR / "euler_gmp_prep"
    euler_in = (
        f"0x{p1:x}\n0x{p2:x}\n0x{p3:x}\n"
        + "\n".join(str(q) for q in first500 + [3581])
        + "\n"
    )
    eproc = subprocess.run(
        [str(euler_bin)],
        input=euler_in,
        text=True,
        capture_output=True,
        check=False,
    )
    if eproc.returncode != 0:
        raise RuntimeError(f"euler_gmp_prep failed:\n{eproc.stderr}")
    elines = [ln.strip() for ln in eproc.stdout.splitlines() if ln.strip()]
    assert len(elines) == 501, f"Expected 501 lines from euler_gmp_prep, got {len(elines)}"

    euler_witnesses = []
    for q, ln in zip(first500, elines[:500]):
        qt_s, j1_s, j2_s, j3_s, rt1_s, rt2_s, rt3_s = ln.split()
        assert int(qt_s) == q
        j1, j2, j3 = int(j1_s), int(j2_s), int(j3_s)
        assert j1 in (-1, 1) and j1 == j2 == j3, f"Jacobi mismatch at q={q}"
        pos = j1 == 1
        rt1, rt2, rt3 = int(rt1_s, 16), int(rt2_s, 16), int(rt3_s, 16)
        t1 = q if pos else (p1 - q)
        t2 = q if pos else (p2 - q)
        t3 = q if pos else (p3 - q)
        assert (rt1 * rt1) % p1 == t1
        assert (rt2 * rt2) % p2 == t2
        assert (rt3 * rt3) % p3 == t3
        euler_witnesses.append((q, pos, rt1, rt2, rt3))

    # Disagreement at q = 3581
    q_fail = 3581
    qt_s, j1_s, j2_s, j3_s, rt1_s, rt2_s, rt3_s = elines[500].split()
    assert int(qt_s) == q_fail
    j_fail = [int(j1_s), int(j2_s), int(j3_s)]
    r_fail = [int(rt1_s, 16), int(rt2_s, 16), int(rt3_s, 16)]
    p_list = [p1, p2, p3]
    pos_factor = None
    neg_factor = None
    for idx0 in range(3):
        f_idx = idx0 + 1
        pf = p_list[idx0]
        jf = j_fail[idx0]
        rf = r_fail[idx0]
        if jf == 1 and pos_factor is None:
            assert (rf * rf) % pf == q_fail
            pos_factor = (f_idx, rf)
        elif jf == -1 and neg_factor is None:
            assert (rf * rf) % pf == pf - q_fail
            neg_factor = (f_idx, rf)
    assert pos_factor is not None and neg_factor is not None, "Expected sign disagreement at 3581"
    pos_idx, r3581_pos = pos_factor
    neg_idx, r3581_neg = neg_factor
    print(f"  [OK] 500 Euler triples verified; at q=3581: (3581/p{pos_idx})=+1, (3581/p{neg_idx})=-1")

    # Emit RecordConstants.lean
    primes_str = ", ".join(str(q) for q in first500)
    rc_buf = [
        "/-",
        "  SPSP500Verify/RecordConstants.lean: Hexadecimal constants for the 4,584-digit",
        "  (15,227-bit) K=500 Strong Carmichael Pseudoprime n = p1 * p2 * p3.",
        "-/",
        "",
        "namespace SPSP500Verify",
        "",
        f"/-- First prime factor `p₁` (1,528 digits, {p1.bit_length()} bits). -/",
        f"def p1Val : Nat := 0x{p1:x}",
        "",
        f"/-- Second prime factor `p₂` (1,528 digits, {p2.bit_length()} bits), `p₂ - 1 = 5(p₁ - 1)`. -/",
        f"def p2Val : Nat := 0x{p2:x}",
        "",
        f"/-- Third prime factor `p₃` (1,529 digits, {p3.bit_length()} bits), `p₃ - 1 = 29(p₁ - 1)`. -/",
        f"def p3Val : Nat := 0x{p3:x}",
        "",
        f"/-- The 4,584-digit (`{n.bit_length()}`-bit) K=500 Strong Carmichael number `n = p₁ · p₂ · p₃`. -/",
        f"def recordN : Nat := 0x{n:x}",
        "",
        "/-- Odd part `d = (n - 1) / 2` (`v₂(n - 1) = 1`). -/",
        f"def recordD : Nat := 0x{d:x}",
        "",
        f"def h1Val : Nat := 0x{h1:x}",
        f"def h2Val : Nat := 0x{h2:x}",
        f"def h3Val : Nat := 0x{h3:x}",
        "",
        f"def m1Val : Nat := 0x{m1:x}",
        f"def m2Val : Nat := 0x{m2:x}",
        f"def m3Val : Nat := 0x{m3:x}",
        "",
        f"def k1Val : Nat := 0x{k1:x}",
        f"def k2Val : Nat := 0x{k2:x}",
        f"def k3Val : Nat := 0x{k3:x}",
        "",
        f"/-- Euler quadratic-residue witness `(r² mod p{pos_idx}) = 3581` at the 501st prime `3,581`. -/",
        f"def r3581Pos : Nat := 0x{r3581_pos:x}",
        "",
        f"/-- Euler quadratic-nonresidue witness `(r² mod p{neg_idx}) = p{neg_idx} - 3581` at `3,581`. -/",
        f"def r3581Neg : Nat := 0x{r3581_neg:x}",
        "",
        "/-- The first 500 consecutive prime numbers (`2` through `3,571`). -/",
        f"def first500Primes : List Nat := [{primes_str}]",
        "",
        "end SPSP500Verify",
        "",
    ]
    (PKG_DIR / "RecordConstants.lean").write_text("\n".join(rc_buf), encoding="utf-8")

    # Emit 10 Euler chunks of 50 primes each
    for c_idx in range(10):
        chunk = euler_witnesses[c_idx * 50 : (c_idx + 1) * 50]
        c_num = f"{c_idx + 1:02d}"
        c_primes = ", ".join(str(w[0]) for w in chunk)
        w_lines = []
        for q, pos, rt1, rt2, rt3 in chunk:
            pos_str = "true" if pos else "false"
            w_lines.append(f"  ⟨{q}, {pos_str}, 0x{rt1:x}, 0x{rt2:x}, 0x{rt3:x}⟩")
        w_body = ",\n".join(w_lines)
        ebuf = [
            f"/- Auto-generated Euler quadratic-root witness chunk {c_num} "
            f"(primes {chunk[0][0]}..{chunk[-1][0]}, 50 bases). -/",
            "import SPSP500Verify.KorseltStrongTheory",
            "import SPSP500Verify.RecordConstants",
            "",
            "namespace SPSP500Verify",
            "",
            "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 0",
            "",
            f"def primesChunk{c_num} : List Nat := [{c_primes}]",
            "",
            f"private def eulerWitnesses{c_num} : List EulerTripleWitness := [",
            w_body,
            "]",
            "",
            f"private theorem euler_map_{c_num} : eulerWitnesses{c_num}.map (·.q) = primesChunk{c_num} := by",
            "  decide",
            "",
            f"private theorem euler_check_{c_num} :",
            f"    checkEulerBatch p1Val p2Val p3Val eulerWitnesses{c_num} = true := by",
            "  decide",
            "",
            f"theorem strongPSP_chunk_{c_num}",
            "    (P : StrongCarmichaelParams p1Val p2Val p3Val recordN recordD",
            "           h1Val h2Val h3Val m1Val m2Val m3Val) :",
            f"    ∀ q ∈ primesChunk{c_num}, IsPrime q ∧ IsStrongPSP recordN q := by",
            f"  rw [← euler_map_{c_num}]",
            f"  exact strongPSP_of_checkEulerBatch P euler_check_{c_num}",
            "",
            "end SPSP500Verify",
            "",
        ]
        (EULER_DIR / f"Chunk_{c_num}.lean").write_text("\n".join(ebuf), encoding="utf-8")

    # Emit StrongCarmichaelCert.lean
    sc_buf = [
        "/-",
        "  SPSP500Verify/StrongCarmichaelCert.lean: Top-level pure-kernel certificate assembly",
        "  for the 4,584-digit (15,227-bit) K=500 Strong Carmichael Pseudoprime record.",
        "-/",
        "",
        "import SPSP500Verify.Core",
        "import SPSP500Verify.KorseltStrongTheory",
        "import SPSP500Verify.RecordConstants",
        "import SPSP500Verify.P1Cert",
        "import SPSP500Verify.P2Cert",
        "import SPSP500Verify.P3Cert",
        *[f"import SPSP500Verify.Euler.Chunk_{i:02d}" for i in range(1, 11)],
        "",
        "namespace SPSP500Verify",
        "",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
        "/-! ### 1. Kernel-Verified Record Arithmetic & Erdős–Arnault `(1, 5, 29)` Structure -/",
        "",
        "theorem p1_lt_p2 : p1Val < p2Val := by decide",
        "theorem p2_lt_p3 : p2Val < p3Val := by decide",
        "theorem recordN_ge_3 : recordN ≥ 3 := by decide",
        "theorem p1_ge_3 : p1Val ≥ 3 := by decide",
        "theorem p2_ge_3 : p2Val ≥ 3 := by decide",
        "theorem p3_ge_3 : p3Val ≥ 3 := by decide",
        "theorem record_prod_eq : p1Val * p2Val * p3Val = recordN := by decide",
        "theorem record_ratio_p2 : p2Val - 1 = 5 * (p1Val - 1) := by decide",
        "theorem record_ratio_p3 : p3Val - 1 = 29 * (p1Val - 1) := by decide",
        "theorem record_mod8 : p1Val % 8 = 7 ∧ p2Val % 8 = 7 ∧ p3Val % 8 = 7 := by decide",
        "theorem record_bit_bounds : (1 <<< 15226) ≤ recordN ∧ recordN < (1 <<< 15227) := by decide",
        "",
        "theorem record_korselt_1 : (p1Val - 1) * k1Val = recordN - 1 := by decide",
        "theorem record_korselt_2 : (p2Val - 1) * k2Val = recordN - 1 := by decide",
        "theorem record_korselt_3 : (p3Val - 1) * k3Val = recordN - 1 := by decide",
        "",
        "theorem record_n1_eq : recordN - 1 = 2 * recordD := by decide",
        "theorem recordD_odd : recordD % 2 = 1 := by decide",
        "theorem record_p1h : p1Val - 1 = 2 * h1Val := by decide",
        "theorem record_p2h : p2Val - 1 = 2 * h2Val := by decide",
        "theorem record_p3h : p3Val - 1 = 2 * h3Val := by decide",
        "theorem record_h1_odd : h1Val % 2 = 1 := by decide",
        "theorem record_h2_odd : h2Val % 2 = 1 := by decide",
        "theorem record_h3_odd : h3Val % 2 = 1 := by decide",
        "theorem record_d1 : recordD = (p1Val - 1) * m1Val + h1Val := by decide",
        "theorem record_d2 : recordD = (p2Val - 1) * m2Val + h2Val := by decide",
        "theorem record_d3 : recordD = (p3Val - 1) * m3Val + h3Val := by decide",
        "",
        "theorem p1_dvd_recordN : p1Val ∣ recordN :=",
        "  ⟨p2Val * p3Val, by rw [← Nat.mul_assoc, record_prod_eq]⟩",
        "",
        "theorem p2_dvd_recordN : p2Val ∣ recordN :=",
        "  ⟨p1Val * p3Val, by rw [← Nat.mul_assoc, Nat.mul_comm p2Val p1Val, record_prod_eq]⟩",
        "",
        "theorem p3_dvd_recordN : p3Val ∣ recordN :=",
        "  ⟨p1Val * p2Val, by rw [Nat.mul_comm p3Val (p1Val * p2Val), record_prod_eq]⟩",
        "",
        "/-- Exact factorization, ordering, `(1, 5, 29)` family identity, and `15,227`-bit width. -/",
        "theorem record_factorization :",
        "    p1Val * p2Val * p3Val = recordN ∧",
        "    p1Val < p2Val ∧ p2Val < p3Val ∧",
        "    p2Val - 1 = 5 * (p1Val - 1) ∧",
        "    p3Val - 1 = 29 * (p1Val - 1) ∧",
        "    (1 <<< 15226) ≤ recordN ∧ recordN < (1 <<< 15227) :=",
        "  ⟨record_prod_eq, p1_lt_p2, p2_lt_p3, record_ratio_p2, record_ratio_p3,",
        "   record_bit_bounds.1, record_bit_bounds.2⟩",
        "",
        "/-! ### 2. Korselt Carmichael Certificate (`IsCarmichael recordN`) -/",
        "",
        "theorem record_params (hhw : HasseWeilReduction) :",
        "    StrongCarmichaelParams p1Val p2Val p3Val recordN recordD",
        "      h1Val h2Val h3Val m1Val m2Val m3Val :=",
        "  { hp1   := p1_prime hhw",
        "    hp2   := p2_prime hhw",
        "    hp3   := p3_prime hhw",
        "    h12   := p1_lt_p2",
        "    h23   := p2_lt_p3",
        "    hn3   := recordN_ge_3",
        "    hprod := record_prod_eq",
        "    hn1   := record_n1_eq",
        "    hdodd := recordD_odd",
        "    hp1h  := record_p1h",
        "    hp2h  := record_p2h",
        "    hp3h  := record_p3h",
        "    hh1   := record_h1_odd",
        "    hh2   := record_h2_odd",
        "    hh3   := record_h3_odd",
        "    hd1   := record_d1",
        "    hd2   := record_d2",
        "    hd3   := record_d3 }",
        "",
        "/-- `recordN` is a genuine Carmichael number (`n ≥ 2`, composite, `a^n ≡ a (mod n)` for all `a`). -/",
        "theorem record_is_carmichael (hhw : HasseWeilReduction) : IsCarmichael recordN :=",
        "  carmichael_of_three_primes",
        "    (p1_prime hhw) (p2_prime hhw) (p3_prime hhw)",
        "    p1_lt_p2 p2_lt_p3 record_prod_eq",
        "    record_korselt_1 record_korselt_2 record_korselt_3",
        "",
        "/-! ### 3. Exactness of `first500Primes` & Strong PSP Across All 500 Prime Bases -/",
        "",
        "private def isStrictlyInc : List Nat → Bool",
        "  | [] => true",
        "  | [_] => true",
        "  | x :: y :: rest => Bool.and (Nat.ble (x + 1) y) (isStrictlyInc (y :: rest))",
        "",
        "private theorem pairwise_lt_of_isStrictlyInc :",
        "    ∀ (xs : List Nat), isStrictlyInc xs = true → List.Pairwise (· < ·) xs",
        "  | [], _ => List.Pairwise.nil",
        "  | [_], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil",
        "  | x :: y :: rest, h => by",
        "    unfold isStrictlyInc at h",
        "    simp only [Bool.and_eq_true, Nat.ble_eq] at h",
        "    have ih := pairwise_lt_of_isStrictlyInc (y :: rest) h.2",
        "    refine List.Pairwise.cons ?_ ih",
        "    intro z hz",
        "    simp only [List.mem_cons] at hz",
        "    rcases hz with rfl | hmem",
        "    · omega",
        "    · cases ih with",
        "      | cons hrel _ =>",
        "        have hyz : y < z := hrel z hmem",
        "        omega",
        "",
        "private theorem nodup_of_pairwise_lt : ∀ {xs : List Nat}, List.Pairwise (· < ·) xs → xs.Nodup",
        "  | _, List.Pairwise.nil => List.Pairwise.nil",
        "  | _, List.Pairwise.cons hrel hrest =>",
        "    List.Pairwise.cons (fun z hz => Nat.ne_of_lt (hrel z hz)) (nodup_of_pairwise_lt hrest)",
        "",
        "private def checkAllLe (bound : Nat) : List Nat → Bool",
        "  | [] => true",
        "  | x :: xs => Bool.and (Nat.ble x bound) (checkAllLe bound xs)",
        "",
        "private theorem all_le_of_checkAllLe {bound : Nat} :",
        "    ∀ {xs : List Nat}, checkAllLe bound xs = true → ∀ x ∈ xs, x ≤ bound",
        "  | [], _, x, hx => nomatch hx",
        "  | y :: ys, h, x, hx => by",
        "    unfold checkAllLe at h",
        "    simp only [Bool.and_eq_true, Nat.ble_eq] at h",
        "    simp only [List.mem_cons] at hx",
        "    rcases hx with rfl | hmem",
        "    · exact h.1",
        "    · exact all_le_of_checkAllLe h.2 x hmem",
        "",
        "private theorem first500Primes_chunks :",
        "    first500Primes =",
        "      primesChunk01 ++ (primesChunk02 ++ (primesChunk03 ++ (primesChunk04 ++",
        "      (primesChunk05 ++ (primesChunk06 ++ (primesChunk07 ++ (primesChunk08 ++",
        "      (primesChunk09 ++ primesChunk10)))))))) := by",
        "  decide",
        "",
        "theorem record_500_primes_strongPSP (hhw : HasseWeilReduction) :",
        "    ∀ q ∈ first500Primes, IsPrime q ∧ IsStrongPSP recordN q := by",
        "  have P := record_params hhw",
        "  intro q hq",
        "  rw [first500Primes_chunks] at hq",
        "  simp only [List.mem_append] at hq",
        "  rcases hq with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10",
        "  · exact strongPSP_chunk_01 P q h1",
        "  · exact strongPSP_chunk_02 P q h2",
        "  · exact strongPSP_chunk_03 P q h3",
        "  · exact strongPSP_chunk_04 P q h4",
        "  · exact strongPSP_chunk_05 P q h5",
        "  · exact strongPSP_chunk_06 P q h6",
        "  · exact strongPSP_chunk_07 P q h7",
        "  · exact strongPSP_chunk_08 P q h8",
        "  · exact strongPSP_chunk_09 P q h9",
        "  · exact strongPSP_chunk_10 P q h10",
        "",
        "theorem record_strong_psp_500_primes (hhw : HasseWeilReduction) :",
        "    ∀ q ∈ first500Primes, IsStrongPSP recordN q :=",
        "  fun q hq => (record_500_primes_strongPSP hhw q hq).2",
        "",
        "private theorem bases_cover_3580 : checkBasesCover first500Primes 3579 2 = true := by",
        "  decide",
        "",
        "private theorem first500_strictly_inc : isStrictlyInc first500Primes = true := by",
        "  decide",
        "",
        "private theorem first500_le_3571 : checkAllLe 3571 first500Primes = true := by",
        "  decide",
        "",
        "private theorem first500_len : first500Primes.length = 500 := by",
        "  decide",
        "",
        "/-- `first500Primes` has length 500, no duplicates, consists strictly of primes `≤ 3,571`,",
        "    and contains **every** prime `p ≤ 3,580` (zero omitted primes). -/",
        "theorem first500Primes_exact (hhw : HasseWeilReduction) :",
        "    first500Primes.length = 500 ∧",
        "    first500Primes.Nodup ∧",
        "    (∀ q ∈ first500Primes, IsPrime q ∧ q ≤ 3571) ∧",
        "    (∀ p : Nat, IsPrime p → p ≤ 3580 → p ∈ first500Primes) := by",
        "  refine ⟨first500_len,",
        "          nodup_of_pairwise_lt (pairwise_lt_of_isStrictlyInc first500Primes first500_strictly_inc),",
        "          ?_, ?_⟩",
        "  · intro q hq",
        "    exact ⟨(record_500_primes_strongPSP hhw q hq).1, all_le_of_checkAllLe first500_le_3571 q hq⟩",
        "  · intro p hp hle",
        "    exact all_primes_lt_in_list_of_cover bases_cover_3580 p hp (by omega)",
        "",
        "/-! ### 4. Lifting to All 3,579 Consecutive Integer Bases `2 ≤ a ≤ 3,580` -/",
        "",
        "/-- `recordN` is a Pomerance–Selfridge–Wagstaff Strong Probable Prime to **every**",
        "    consecutive integer base `2 ≤ a ≤ 3,580` (`3,579` bases total). -/",
        "theorem record_strong_psp_all_3579_bases (hhw : HasseWeilReduction) :",
        "    ∀ a : Nat, 2 ≤ a → a ≤ 3580 → IsStrongPSP recordN a := by",
        "  intro a hlo hhi",
        "  exact all_bases_strongPSP_of_cover",
        "    recordN_ge_3 recordD_odd record_n1_eq",
        "    (record_strong_psp_500_primes hhw)",
        "    bases_cover_3580 a hlo (by omega)",
        "",
        "/-! ### 5. Exact Non-Strong-Pseudoprime Proof at the 501st Prime `q = 3,581` -/",
        "",
        "theorem prime_3581 : IsPrime 3581 :=",
        "  prime_of_checkNoDiv2D (step := 60) (outer := 1) (by decide) (by decide) (by decide)",
        "",
        f"private theorem euler_3581_pos_sq : (r3581Pos * r3581Pos) % p{pos_idx}Val = 3581 := by",
        "  decide",
        "",
        f"private theorem euler_3581_neg_sq : (r3581Neg * r3581Neg) % p{neg_idx}Val = p{neg_idx}Val - 3581 := by",
        "  decide",
        "",
        "/-- `3,581` is prime (hence the exact 501st prime) and `recordN` is **not** a strong",
        "    probable prime to base `3,581`, establishing `K = 500` as exact. -/",
        "theorem record_fails_at_3581 (hhw : HasseWeilReduction) :",
        "    IsPrime 3581 ∧ ¬ IsStrongPSP recordN 3581 := by",
        "  refine ⟨prime_3581, ?_⟩",
        f"  have hlt_pos : 3581 < p{pos_idx}Val := by decide",
        f"  have hlt_neg : 3581 < p{neg_idx}Val := by decide",
        f"  have hpos : 3581 ^ recordD % p{pos_idx}Val = 1 :=",
        f"    euler_pos_mod_prime (p{pos_idx}_prime hhw) (by decide) hlt_pos",
        f"      record_p{pos_idx}h record_d{pos_idx} euler_3581_pos_sq",
        f"  have hneg : 3581 ^ recordD % p{neg_idx}Val = p{neg_idx}Val - 1 :=",
        f"    euler_neg_mod_prime (p{neg_idx}_prime hhw) (by decide) hlt_neg",
        f"      record_p{neg_idx}h record_h{neg_idx}_odd record_d{neg_idx} euler_3581_neg_sq",
        "  exact not_strongPSP_of_disagree",
        "    recordN_ge_3 recordD_odd record_n1_eq",
        f"    p{pos_idx}_ge_3 p{neg_idx}_ge_3",
        f"    p{pos_idx}_dvd_recordN p{neg_idx}_dvd_recordN",
        "    hpos hneg",
        "",
        "end SPSP500Verify",
        "",
    ]
    (PKG_DIR / "StrongCarmichaelCert.lean").write_text("\n".join(sc_buf), encoding="utf-8")

    # Emit umbrella SPSP500Verify.lean
    umbrella_buf = [
        "/-",
        "  SPSP500Verify.lean: Root umbrella module for the pure-kernel Lean v4.37.1 verification",
        "  of the 4,584-digit (15,227-bit) K=500 Strong Carmichael Pseudoprime record.",
        "-/",
        "",
        "import SPSP500Verify.Core",
        "import SPSP500Verify.KorseltStrongTheory",
        "import SPSP500Verify.RecordConstants",
        "import SPSP500Verify.P1Cert",
        "import SPSP500Verify.P2Cert",
        "import SPSP500Verify.P3Cert",
        "import SPSP500Verify.StrongCarmichaelCert",
        "",
    ]
    (LEAN_DIR / "SPSP500Verify.lean").write_text("\n".join(umbrella_buf), encoding="utf-8")

    print(f"==> DONE in {time.time() - t0:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
