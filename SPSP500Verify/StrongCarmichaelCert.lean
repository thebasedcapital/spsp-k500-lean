/-
  SPSP500Verify/StrongCarmichaelCert.lean: Top-level pure-kernel certificate assembly
  for the 4,584-digit (15,227-bit) K=500 Strong Carmichael Pseudoprime record.
-/

import SPSP500Verify.Core
import SPSP500Verify.KorseltStrongTheory
import SPSP500Verify.RecordConstants
import SPSP500Verify.P1Cert
import SPSP500Verify.P2Cert
import SPSP500Verify.P3Cert
import SPSP500Verify.Euler.Chunk_01
import SPSP500Verify.Euler.Chunk_02
import SPSP500Verify.Euler.Chunk_03
import SPSP500Verify.Euler.Chunk_04
import SPSP500Verify.Euler.Chunk_05
import SPSP500Verify.Euler.Chunk_06
import SPSP500Verify.Euler.Chunk_07
import SPSP500Verify.Euler.Chunk_08
import SPSP500Verify.Euler.Chunk_09
import SPSP500Verify.Euler.Chunk_10

namespace SPSP500Verify

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ### 1. Kernel-Verified Record Arithmetic & Erdős–Arnault `(1, 5, 29)` Structure -/

theorem p1_lt_p2 : p1Val < p2Val := by decide
theorem p2_lt_p3 : p2Val < p3Val := by decide
theorem recordN_ge_3 : recordN ≥ 3 := by decide
theorem p1_ge_3 : p1Val ≥ 3 := by decide
theorem p2_ge_3 : p2Val ≥ 3 := by decide
theorem p3_ge_3 : p3Val ≥ 3 := by decide
theorem record_prod_eq : p1Val * p2Val * p3Val = recordN := by decide
theorem record_ratio_p2 : p2Val - 1 = 5 * (p1Val - 1) := by decide
theorem record_ratio_p3 : p3Val - 1 = 29 * (p1Val - 1) := by decide
theorem record_mod8 : p1Val % 8 = 7 ∧ p2Val % 8 = 7 ∧ p3Val % 8 = 7 := by decide
theorem record_bit_bounds : (1 <<< 15226) ≤ recordN ∧ recordN < (1 <<< 15227) := by decide

theorem record_korselt_1 : (p1Val - 1) * k1Val = recordN - 1 := by decide
theorem record_korselt_2 : (p2Val - 1) * k2Val = recordN - 1 := by decide
theorem record_korselt_3 : (p3Val - 1) * k3Val = recordN - 1 := by decide

theorem record_n1_eq : recordN - 1 = 2 * recordD := by decide
theorem recordD_odd : recordD % 2 = 1 := by decide
theorem record_p1h : p1Val - 1 = 2 * h1Val := by decide
theorem record_p2h : p2Val - 1 = 2 * h2Val := by decide
theorem record_p3h : p3Val - 1 = 2 * h3Val := by decide
theorem record_h1_odd : h1Val % 2 = 1 := by decide
theorem record_h2_odd : h2Val % 2 = 1 := by decide
theorem record_h3_odd : h3Val % 2 = 1 := by decide
theorem record_d1 : recordD = (p1Val - 1) * m1Val + h1Val := by decide
theorem record_d2 : recordD = (p2Val - 1) * m2Val + h2Val := by decide
theorem record_d3 : recordD = (p3Val - 1) * m3Val + h3Val := by decide

theorem p1_dvd_recordN : p1Val ∣ recordN :=
  ⟨p2Val * p3Val, by rw [← Nat.mul_assoc, record_prod_eq]⟩

theorem p2_dvd_recordN : p2Val ∣ recordN :=
  ⟨p1Val * p3Val, by rw [← Nat.mul_assoc, Nat.mul_comm p2Val p1Val, record_prod_eq]⟩

theorem p3_dvd_recordN : p3Val ∣ recordN :=
  ⟨p1Val * p2Val, by rw [Nat.mul_comm p3Val (p1Val * p2Val), record_prod_eq]⟩

/-- Exact factorization, ordering, `(1, 5, 29)` family identity, and `15,227`-bit width. -/
theorem record_factorization :
    p1Val * p2Val * p3Val = recordN ∧
    p1Val < p2Val ∧ p2Val < p3Val ∧
    p2Val - 1 = 5 * (p1Val - 1) ∧
    p3Val - 1 = 29 * (p1Val - 1) ∧
    (1 <<< 15226) ≤ recordN ∧ recordN < (1 <<< 15227) :=
  ⟨record_prod_eq, p1_lt_p2, p2_lt_p3, record_ratio_p2, record_ratio_p3,
   record_bit_bounds.1, record_bit_bounds.2⟩

/-! ### 2. Korselt Carmichael Certificate (`IsCarmichael recordN`) -/

theorem record_params (hhw : HasseWeilReduction) :
    StrongCarmichaelParams p1Val p2Val p3Val recordN recordD
      h1Val h2Val h3Val m1Val m2Val m3Val :=
  { hp1   := p1_prime hhw
    hp2   := p2_prime hhw
    hp3   := p3_prime hhw
    h12   := p1_lt_p2
    h23   := p2_lt_p3
    hn3   := recordN_ge_3
    hprod := record_prod_eq
    hn1   := record_n1_eq
    hdodd := recordD_odd
    hp1h  := record_p1h
    hp2h  := record_p2h
    hp3h  := record_p3h
    hh1   := record_h1_odd
    hh2   := record_h2_odd
    hh3   := record_h3_odd
    hd1   := record_d1
    hd2   := record_d2
    hd3   := record_d3 }

/-- `recordN` is a genuine Carmichael number (`n ≥ 2`, composite, `a^n ≡ a (mod n)` for all `a`). -/
theorem record_is_carmichael (hhw : HasseWeilReduction) : IsCarmichael recordN :=
  carmichael_of_three_primes
    (p1_prime hhw) (p2_prime hhw) (p3_prime hhw)
    p1_lt_p2 p2_lt_p3 record_prod_eq
    record_korselt_1 record_korselt_2 record_korselt_3

/-! ### 3. Exactness of `first500Primes` & Strong PSP Across All 500 Prime Bases -/

private def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => Bool.and (Nat.ble (x + 1) y) (isStrictlyInc (y :: rest))

private theorem pairwise_lt_of_isStrictlyInc :
    ∀ (xs : List Nat), isStrictlyInc xs = true → List.Pairwise (· < ·) xs
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | x :: y :: rest, h => by
    unfold isStrictlyInc at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    have ih := pairwise_lt_of_isStrictlyInc (y :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hmem
    · omega
    · cases ih with
      | cons hrel _ =>
        have hyz : y < z := hrel z hmem
        omega

private theorem nodup_of_pairwise_lt : ∀ {xs : List Nat}, List.Pairwise (· < ·) xs → xs.Nodup
  | _, List.Pairwise.nil => List.Pairwise.nil
  | _, List.Pairwise.cons hrel hrest =>
    List.Pairwise.cons (fun z hz => Nat.ne_of_lt (hrel z hz)) (nodup_of_pairwise_lt hrest)

private def checkAllLe (bound : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => Bool.and (Nat.ble x bound) (checkAllLe bound xs)

private theorem all_le_of_checkAllLe {bound : Nat} :
    ∀ {xs : List Nat}, checkAllLe bound xs = true → ∀ x ∈ xs, x ≤ bound
  | [], _, x, hx => nomatch hx
  | y :: ys, h, x, hx => by
    unfold checkAllLe at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact h.1
    · exact all_le_of_checkAllLe h.2 x hmem

private theorem first500Primes_chunks :
    first500Primes =
      primesChunk01 ++ (primesChunk02 ++ (primesChunk03 ++ (primesChunk04 ++
      (primesChunk05 ++ (primesChunk06 ++ (primesChunk07 ++ (primesChunk08 ++
      (primesChunk09 ++ primesChunk10)))))))) := by
  decide

theorem record_500_primes_strongPSP (hhw : HasseWeilReduction) :
    ∀ q ∈ first500Primes, IsPrime q ∧ IsStrongPSP recordN q := by
  have P := record_params hhw
  intro q hq
  rw [first500Primes_chunks] at hq
  simp only [List.mem_append] at hq
  rcases hq with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact strongPSP_chunk_01 P q h1
  · exact strongPSP_chunk_02 P q h2
  · exact strongPSP_chunk_03 P q h3
  · exact strongPSP_chunk_04 P q h4
  · exact strongPSP_chunk_05 P q h5
  · exact strongPSP_chunk_06 P q h6
  · exact strongPSP_chunk_07 P q h7
  · exact strongPSP_chunk_08 P q h8
  · exact strongPSP_chunk_09 P q h9
  · exact strongPSP_chunk_10 P q h10

theorem record_strong_psp_500_primes (hhw : HasseWeilReduction) :
    ∀ q ∈ first500Primes, IsStrongPSP recordN q :=
  fun q hq => (record_500_primes_strongPSP hhw q hq).2

private theorem bases_cover_3580 : checkBasesCover first500Primes 3579 2 = true := by
  decide

private theorem first500_strictly_inc : isStrictlyInc first500Primes = true := by
  decide

private theorem first500_le_3571 : checkAllLe 3571 first500Primes = true := by
  decide

private theorem first500_len : first500Primes.length = 500 := by
  decide

/-- `first500Primes` has length 500, no duplicates, consists strictly of primes `≤ 3,571`,
    and contains **every** prime `p ≤ 3,580` (zero omitted primes). -/
theorem first500Primes_exact (hhw : HasseWeilReduction) :
    first500Primes.length = 500 ∧
    first500Primes.Nodup ∧
    (∀ q ∈ first500Primes, IsPrime q ∧ q ≤ 3571) ∧
    (∀ p : Nat, IsPrime p → p ≤ 3580 → p ∈ first500Primes) := by
  refine ⟨first500_len,
          nodup_of_pairwise_lt (pairwise_lt_of_isStrictlyInc first500Primes first500_strictly_inc),
          ?_, ?_⟩
  · intro q hq
    exact ⟨(record_500_primes_strongPSP hhw q hq).1, all_le_of_checkAllLe first500_le_3571 q hq⟩
  · intro p hp hle
    exact all_primes_lt_in_list_of_cover bases_cover_3580 p hp (by omega)

/-! ### 4. Lifting to All 3,579 Consecutive Integer Bases `2 ≤ a ≤ 3,580` -/

/-- `recordN` is a Pomerance–Selfridge–Wagstaff Strong Probable Prime to **every**
    consecutive integer base `2 ≤ a ≤ 3,580` (`3,579` bases total). -/
theorem record_strong_psp_all_3579_bases (hhw : HasseWeilReduction) :
    ∀ a : Nat, 2 ≤ a → a ≤ 3580 → IsStrongPSP recordN a := by
  intro a hlo hhi
  exact all_bases_strongPSP_of_cover
    recordN_ge_3 recordD_odd record_n1_eq
    (record_strong_psp_500_primes hhw)
    bases_cover_3580 a hlo (by omega)

/-! ### 5. Exact Non-Strong-Pseudoprime Proof at the 501st Prime `q = 3,581` -/

theorem prime_3581 : IsPrime 3581 :=
  prime_of_checkNoDiv2D (step := 60) (outer := 1) (by decide) (by decide) (by decide)

private theorem euler_3581_pos_sq : (r3581Pos * r3581Pos) % p2Val = 3581 := by
  decide

private theorem euler_3581_neg_sq : (r3581Neg * r3581Neg) % p1Val = p1Val - 3581 := by
  decide

/-- `3,581` is prime (hence the exact 501st prime) and `recordN` is **not** a strong
    probable prime to base `3,581`, establishing `K = 500` as exact. -/
theorem record_fails_at_3581 (hhw : HasseWeilReduction) :
    IsPrime 3581 ∧ ¬ IsStrongPSP recordN 3581 := by
  refine ⟨prime_3581, ?_⟩
  have hlt_pos : 3581 < p2Val := by decide
  have hlt_neg : 3581 < p1Val := by decide
  have hpos : 3581 ^ recordD % p2Val = 1 :=
    euler_pos_mod_prime (p2_prime hhw) (by decide) hlt_pos
      record_p2h record_d2 euler_3581_pos_sq
  have hneg : 3581 ^ recordD % p1Val = p1Val - 1 :=
    euler_neg_mod_prime (p1_prime hhw) (by decide) hlt_neg
      record_p1h record_h1_odd record_d1 euler_3581_neg_sq
  exact not_strongPSP_of_disagree
    recordN_ge_3 recordD_odd record_n1_eq
    p2_ge_3 p1_ge_3
    p2_dvd_recordN p1_dvd_recordN
    hpos hneg

end SPSP500Verify
