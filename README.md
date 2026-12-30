> **Moved to [thebasedcapital/math/spsp-k500-lean](https://github.com/thebasedcapital/math/tree/main/spsp-k500-lean).**
> This standalone repository is archived for historical links and citations. All active files, releases, and future math work live in [`thebasedcapital/math`](https://github.com/thebasedcapital/math).

# Proof, from first principles.

Most composite numbers give themselves away almost immediately under standard primality tests. This one doesn't. Built from three giant primes moving in lockstep, it passes as prime across a longer unbroken streak of checks than any composite number ever found, before finally revealing itself on the very next test.

`spsp-k500-lean` turns that discovery into mathematical certainty. Every link in the proof is checked directly inside the Lean kernel from the ground up, with no external math libraries, no unproved assumptions, and no shortcuts. One command replays the entire proof on your own machine in minutes.

## Why It Holds Up

- **Nothing taken on faith.** The primality of all three factors, their exact product, and the Carmichael structure binding them together are proved step by step from elementary arithmetic inside the Lean kernel.
- **Every check accounted for.** Every prime test the number fools, along with every composite base in between, is formally verified right up to the exact prime check where the disguise breaks.
- **Built for effortless audit.** All theorem statements live in `Challenge.lean`, completely separated from the certificate proofs in `Solution.lean`. You can read and audit every mathematical claim in seconds without wading through proof scripts.
- **Zero external dependencies.** Built strictly on core Lean, with no Mathlib imports, no `sorry`, no `native_decide`, and no custom axioms. Classical elliptic-curve reduction is passed transparently as an explicit `HasseWeilReduction` hypothesis in `SPSP500Verify/Core.lean`.

## Replay It Yourself

Install [`elan`](https://github.com/leanprover/elan) and run:

```bash
shasum -a 256 -c SHA256SUMS.txt
./verify.sh
```

`verify.sh` compiles the proof in memory-bounded parallel waves, audits the logical axioms of every theorem via `Check.lean`, and replays the complete proof from scratch in a single fresh standalone kernel (`leanchecker --fresh Solution`). Pass `--skip-fresh-replay` for a faster build-and-axiom check.

To regenerate every Lean certificate shard directly from the raw Primo certificates in [`thebasedcapital/spsp-k500-record`](https://github.com/thebasedcapital/spsp-k500-record) (requires a C compiler and GMP):

```bash
make -C tools
python3 -u tools/emit_spsp_k500_lean.py --record-dir ../spsp-k500-record
./verify.sh
```

## Companion Record & Reference Map

- **Discovery & Certificate Archive:** [`thebasedcapital/spsp-k500-record`](https://github.com/thebasedcapital/spsp-k500-record) · [Zenodo Archive](https://doi.org/10.5281/zenodo.25775521)
- **FactorDB Entries:** [Composite $n$](https://factordb.com/index.php?id=1100000016707962383) · [Factor $p_1$](https://factordb.com/index.php?id=1100000016707952177) · [Factor $p_2$](https://factordb.com/index.php?id=1100000016707953718) · [Factor $p_3$](https://factordb.com/index.php?id=1100000016707954146)

| Claim (`Challenge.lean`) | Proof (`Solution.lean`) | What It Certifies |
| :--- | :--- | :--- |
| `RecordFactorizationStmt` | `record_factorization_solution` | Exact product $p_1 p_2 p_3 = n$, factor ordering, and Erdos-Arnault family ratios (zero axioms) |
| `BasePrimesUnconditionalStmt` | `base_primes_unconditional_solution` | Unconditional Pocklington primality of all three certificate base primes |
| `ECPPChainSoundnessStmt` | `ecpp_chain_soundness_solution` | Inductive soundness of Goldwasser-Kilian / Atkin-Morain elliptic-curve primality chains |
| `ThreeFactorsECPPPrimeStmt` | `three_factors_ecpp_prime_solution` | Full projective elliptic-curve verification of all three prime factors |
| `KorseltSufficiencyStmt` | `korselt_sufficiency_solution` | Korselt's Carmichael sufficiency theorem over arbitrary duplicate-free prime lists |
| `RecordCarmichaelStmt` | `record_carmichael_solution` | `IsCarmichael recordN`: composite $n$ satisfying $a^n \equiv a \pmod n$ for every integer $a$ |
| `First500PrimesExactStmt` | `first_500_primes_exact_solution` | Exactness, duplicate-freedom, primality, and gap-free completeness of the prime base list |
| `RecordStrongPSP500PrimesStmt` | `record_strong_psp_500_primes_solution` | Strong probable primality across the entire consecutive prime-base streak |
| `RecordStrongPSPAll3579BasesStmt` | `record_strong_psp_all_3579_bases_solution` | Multiplicative lifting to every consecutive integer base prior to the first failure |
| `RecordExactMinimality3581Stmt` | `record_exact_minimality_3581_solution` | Primality of the first failing base and refutation of strong probable primality there |

## Layout

- `Challenge.lean`: Standalone theorem statements (imports only core definitions and constants).
- `Solution.lean`: Complete proofs discharging every statement in `Challenge.lean`.
- `Check.lean`: Kernel axiom audit across all core and headline theorems.
- `SPSP500Verify/`: Self-contained number theory, elliptic-curve engine, Korselt and strong-pseudoprime theory, and certificate shards.
- `tools/`: Portable C/GMP precomputers and shard emitter (`Makefile`, `ecpp_gmp_prep.c`, `euler_gmp_prep.c`, `emit_spsp_k500_lean.py`).
- `verify.sh`, `SHA256SUMS.txt`, `formalization.yaml`, `CITATION.cff`, `LICENSE`: Reproducibility harness, checksums, and citation metadata.
