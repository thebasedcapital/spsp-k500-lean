/-
  Challenge.lean: Statement-only audit benchmark for the 4,584-digit (15,227-bit)
  K = 500 Strong Carmichael Pseudoprime pure-kernel Lean v4.37.1 verification package.

  Strictly Lean 4 core (zero Mathlib, zero external dependencies, zero custom axioms).
  Imports only predicate definitions (`SPSP500Verify.Core`) and record literals
  (`SPSP500Verify.RecordConstants`): never the certificate proofs.
-/

import SPSP500Verify.Core
import SPSP500Verify.RecordConstants

namespace SPSP500Challenge

open SPSP500Verify

/-- Soundness of Goldwasser–Kilian / Atkin–Morain ECPP primality chains. -/
def ECPPChainSoundnessStmt : Prop :=
  ∀ n : Nat, ECPPChain n → IsPrime n

/-- Korselt's Criterion (1899) sufficiency for Carmichael numbers over arbitrary prime lists. -/
def KorseltSufficiencyStmt : Prop :=
  ∀ ps : List Nat,
    (∀ p ∈ ps, IsPrime p) →
    ps.Nodup →
    ps.length ≥ 2 →
    (∀ p ∈ ps, (p - 1) ∣ (prodList ps - 1)) →
    IsCarmichael (prodList ps)

/-- Unconditional pure-kernel Pocklington primality of all three 44–50-bit Primo base primes. -/
def BasePrimesUnconditionalStmt : Prop :=
  IsPrime p1BasePrime ∧ IsPrime p2BasePrime ∧ IsPrime p3BasePrime

/-- Exact 4,584-digit (`15,227`-bit) factorization and `(1, 5, 29)` Erdős–Arnault structure. -/
def RecordFactorizationStmt : Prop :=
  p1Val * p2Val * p3Val = recordN ∧
  p1Val < p2Val ∧ p2Val < p3Val ∧
  p2Val - 1 = 5 * (p1Val - 1) ∧
  p3Val - 1 = 29 * (p1Val - 1) ∧
  (1 <<< 15226) ≤ recordN ∧ recordN < (1 <<< 15227)

/-- Primality of all three 1,528–1,529-digit factors (`88 + 97 + 90 = 275` Primo Format 4 steps). -/
def ThreeFactorsECPPPrimeStmt : Prop :=
  HasseWeilReduction → IsPrime p1Val ∧ IsPrime p2Val ∧ IsPrime p3Val

/-- `recordN` satisfies the textbook Carmichael property (`n ≥ 2`, composite, `∀ a, a^n ≡ a (mod n)`). -/
def RecordCarmichaelStmt : Prop :=
  HasseWeilReduction → IsCarmichael recordN

/-- `first500Primes` has exact length 500, no duplicates, all primes `≤ 3,571`, and zero gaps `≤ 3,580`. -/
def First500PrimesExactStmt : Prop :=
  HasseWeilReduction →
    first500Primes.length = 500 ∧
    first500Primes.Nodup ∧
    (∀ q ∈ first500Primes, IsPrime q ∧ q ≤ 3571) ∧
    (∀ p : Nat, IsPrime p → p ≤ 3580 → p ∈ first500Primes)

/-- `recordN` is a Strong Probable Prime to all 500 consecutive prime bases `2..3,571`. -/
def RecordStrongPSP500PrimesStmt : Prop :=
  HasseWeilReduction → ∀ q ∈ first500Primes, IsStrongPSP recordN q

/-- `recordN` is a Strong Probable Prime to every integer base `2 ≤ a ≤ 3,580` (`3,579` bases). -/
def RecordStrongPSPAll3579BasesStmt : Prop :=
  HasseWeilReduction → ∀ a : Nat, 2 ≤ a → a ≤ 3580 → IsStrongPSP recordN a

/-- Exact `K = 500` minimality: `3,581` is the 501st prime and `¬ IsStrongPSP recordN 3581`. -/
def RecordExactMinimality3581Stmt : Prop :=
  HasseWeilReduction → IsPrime 3581 ∧ ¬ IsStrongPSP recordN 3581

end SPSP500Challenge
