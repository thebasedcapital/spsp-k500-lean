/-
  SPSP500Verify/Core.lean: Pure Lean v4.37.1 (Zero-Mathlib, Zero-sorry, Zero-native_decide)
  Foundational definitions, Goldwasser–Kilian / Atkin–Morain ECPP soundness, Bézout
  coprimality witnesses, CPS-forced 2-level `Nat.rec` projective elliptic-curve arithmetic
  (`projMul5248`, 5,248-bit capacity), 64-bit Pocklington primality theorem, and unconditional
  pure-kernel primality proofs of all three Primo Format 4 base primes:
    * `p1BasePrime = 624267109020031` (15 digits, 50 bits)
    * `p2BasePrime = 18854809243219`  (14 digits, 45 bits)
    * `p3BasePrime = 17402616680543`  (14 digits, 44 bits)
-/

namespace SPSP500Verify

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-! ### 1. Core Number-Theoretic Predicates -/

/-- Exact textbook primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Product of a list of natural numbers. -/
def prodList : List Nat → Nat
  | [] => 1
  | p :: ps => p * prodList ps

/-- Exact textbook Carmichael number predicate: composite `n ≥ 2` satisfying `a^n ≡ a (mod n)` for all `a`. -/
def IsCarmichael (n : Nat) : Prop :=
  n ≥ 2 ∧ ¬ IsPrime n ∧ ∀ a : Nat, a ^ n % n = a % n

/-- Exact Pomerance–Selfridge–Wagstaff (1980) / Miller–Rabin Strong Probable Prime predicate:
    `n ≥ 3` is odd, `n - 1 = 2^s * d` with `s ≥ 1` and `d` odd, and either `a^d ≡ 1 (mod n)`
    or `a^(2^r * d) ≡ n - 1 (mod n)` for some `0 ≤ r < s`. -/
def IsStrongPSP (n a : Nat) : Prop :=
  n ≥ 3 ∧ n % 2 = 1 ∧
  ∃ s d : Nat, s ≥ 1 ∧ d % 2 = 1 ∧ n - 1 = 2 ^ s * d ∧
    (a ^ d % n = 1 ∨ ∃ r : Nat, r < s ∧ a ^ (2 ^ r * d) % n = n - 1)

/-! ### 2. Bézout Coprimality Witness & Prime Divisibility Helpers -/

/-- Fast Bézout inverse witness for coprimality: replaces ~3,500 Euclidean recursion frames
    on 5,078-bit integers with a single GMP multiplication + modulo check in the kernel. -/
theorem coprime_of_mul_mod_eq_one {x inv n : Nat} (_hn : n ≥ 2)
    (h : (x * inv) % n = 1) : Nat.Coprime x n := by
  let g := Nat.gcd x n
  have hgx : g ∣ x := Nat.gcd_dvd_left x n
  have hgn : g ∣ n := Nat.gcd_dvd_right x n
  have hdiv : n * ((x * inv) / n) + (x * inv) % n = x * inv := Nat.div_add_mod (x * inv) n
  rw [h] at hdiv
  have hle : n * ((x * inv) / n) ≤ x * inv := by omega
  have h1 : x * inv - n * ((x * inv) / n) = 1 := by omega
  have hgd1 : g ∣ x * inv := Nat.dvd_trans hgx (Nat.dvd_mul_right x inv)
  have hgd2 : g ∣ n * ((x * inv) / n) := Nat.dvd_trans hgn (Nat.dvd_mul_right n _)
  have hgd_sub : g ∣ (x * inv - n * ((x * inv) / n)) := Nat.dvd_sub hgd1 hgd2
  rw [h1] at hgd_sub
  exact Nat.eq_one_of_dvd_one hgd_sub

theorem dvd_of_prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := by
      have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | h2
      · exact h1
      · exfalso; exact ha (h2 ▸ Nat.gcd_dvd_right p a)
    exact Nat.Coprime.dvd_of_dvd_mul_left hgcd h

theorem coprime_of_distinct_primes {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) : Nat.Coprime p q := by
  have hd : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  rcases hp.2 _ hd with h1 | h2
  · exact h1
  · exfalso
    have hdpq : p ∣ q := h2 ▸ Nat.gcd_dvd_right p q
    rcases hq.2 _ hdpq with hq1 | hq2
    · have := hp.1; omega
    · exact hne hq2

theorem coprime_prodList {p : Nat} {ps : List Nat}
    (hp : IsPrime p) (hps : ∀ q ∈ ps, IsPrime q) (hnotmem : p ∉ ps) :
    Nat.Coprime p (prodList ps) := by
  induction ps with
  | nil => exact Nat.gcd_one_right p
  | cons q qs ih =>
    simp only [prodList]
    have hq : IsPrime q := hps q (by simp)
    have hne : p ≠ q := fun heq => hnotmem (by simp [heq])
    have hc1 : Nat.Coprime p q := coprime_of_distinct_primes hp hq hne
    have hc2 : Nat.Coprime p (prodList qs) :=
      ih (fun r hr => hps r (by simp [hr])) (fun hm => hnotmem (by simp [hm]))
    exact Nat.Coprime.mul_right hc1 hc2

theorem prodList_dvd_of_forall_dvd {ps : List Nat} {x : Nat}
    (hps : ∀ p ∈ ps, IsPrime p) (hnodup : ps.Nodup)
    (hdvd : ∀ p ∈ ps, p ∣ x) : prodList ps ∣ x := by
  induction ps with
  | nil => exact Nat.one_dvd x
  | cons p qs ih =>
    simp only [prodList]
    have hp : IsPrime p := hps p (by simp)
    have hqs : ∀ q ∈ qs, IsPrime q := fun q hq => hps q (by simp [hq])
    have hnotmem : p ∉ qs := (List.nodup_cons.mp hnodup).1
    have hnd : qs.Nodup := (List.nodup_cons.mp hnodup).2
    have hpx : p ∣ x := hdvd p (by simp)
    have hqx : prodList qs ∣ x := ih hqs hnd (fun q hq => hdvd q (by simp [hq]))
    have hcop : Nat.Coprime p (prodList qs) := coprime_prodList hp hqs hnotmem
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpx hqx

theorem prodList_pos {l : List Nat} (hl : ∀ p ∈ l, IsPrime p) : 1 ≤ prodList l := by
  induction l with
  | nil => decide
  | cons r rs ih =>
    simp only [prodList]
    have hr : 1 ≤ r := by have := (hl r (by simp)).1; omega
    have hrs : 1 ≤ prodList rs := ih (fun x hx => hl x (by simp [hx]))
    exact Nat.mul_pos hr hrs

/-! ### 3. Minimal Prime Factor, Hasse Bound & Goldwasser–Kilian Soundness -/

private theorem exists_prime_dvd {m : Nat} (hm : m ≥ 2) :
    ∃ p : Nat, IsPrime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hm, fun d hd => ?_⟩
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun hm' => hne (Or.inr hm')⟩
      rcases hex with ⟨d, hdvd, hd1, hdm⟩
      have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hdvd; omega
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdvd
      rcases ih d (by omega) (by omega) with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

theorem exists_prime_factor_sq_le {n : Nat} (hn : n ≥ 2) (hcomp : ¬ IsPrime n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n ∧ p * p ≤ n := by
  have hex : ∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n := by
    apply Classical.byContradiction
    intro hno
    apply hcomp
    refine ⟨hn, fun d hd => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0; simp at hd; omega
    · by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
          exact hno ⟨d, hd, by omega, by omega⟩
  rcases hex with ⟨d, hdvd, hd2, hdlt⟩
  rcases hdvd with ⟨k, hk⟩
  have hk2 : k ≥ 2 := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hk; omega
    · by_cases hk1 : k = 1
      · subst hk1; simp at hk; omega
      · omega
  by_cases hle : d ≤ k
  · rcases exists_prime_dvd hd2 with ⟨p, hp, hpd⟩
    have hp_le_d : p ≤ d := Nat.le_of_dvd (by omega) hpd
    exact ⟨p, hp, Nat.dvd_trans hpd ⟨k, hk⟩,
      calc p * p ≤ d * d := Nat.mul_le_mul hp_le_d hp_le_d
        _ ≤ d * k := Nat.mul_le_mul_left d hle
        _ = n := hk.symm⟩
  · rcases exists_prime_dvd hk2 with ⟨p, hp, hpk⟩
    have hp_le_k : p ≤ k := Nat.le_of_dvd (by omega) hpk
    exact ⟨p, hp, Nat.dvd_trans hpk ⟨d, by rw [hk, Nat.mul_comm]⟩,
      calc p * p ≤ k * k := Nat.mul_le_mul hp_le_k hp_le_k
        _ ≤ k * d := Nat.mul_le_mul_left k (by omega)
        _ = d * k := Nat.mul_comm k d
        _ = n := hk.symm⟩

private theorem le_sqrt_of_sq_le {a b : Nat} (h : a * a ≤ b) : a ≤ Nat.sqrt b := by
  by_cases hle : a ≤ Nat.sqrt b
  · exact hle
  · exfalso
    have h1 : Nat.sqrt b + 1 ≤ a := by omega
    have h2 : (Nat.sqrt b + 1) * (Nat.sqrt b + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    have h3 : b < (Nat.sqrt b + 1) * (Nat.sqrt b + 1) := Nat.lt_succ_sqrt b
    omega

def hasseUpper (p : Nat) : Nat := p + 1 + 2 * Nat.sqrt p
def gkBound (n : Nat) : Nat := (Nat.sqrt (Nat.sqrt n) + 2) * (Nat.sqrt (Nat.sqrt n) + 2)

theorem hasseUpper_le_gkBound {p n : Nat} (hpsq : p * p ≤ n) :
    hasseUpper p ≤ gkBound n := by
  have hp_le_s : p ≤ Nat.sqrt n := le_sqrt_of_sq_le hpsq
  let s := Nat.sqrt n
  let r := Nat.sqrt s
  have hs_lt : s < (r + 1) * (r + 1) := Nat.lt_succ_sqrt s
  have hsqrtp_le : Nat.sqrt p ≤ r + 1 := by
    have h1 : Nat.sqrt p ≤ Nat.sqrt s := le_sqrt_of_sq_le (Nat.le_trans (Nat.sqrt_le p) hp_le_s)
    omega
  have hr1_sq : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have hr2_sq : (r + 2) * (r + 2) = r * r + 4 * r + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  show p + 1 + 2 * Nat.sqrt p ≤ (r + 2) * (r + 2)
  omega

theorem gkBound_lt_of_poly {n q r : Nat} (hr : n < r * r * r * r) (hq : (r + 1) * (r + 1) < q) :
    gkBound n < q := by
  have hsq1 : Nat.sqrt n < r * r := by
    by_cases h : Nat.sqrt n < r * r
    · exact h
    · exfalso
      have hge : r * r ≤ Nat.sqrt n := by omega
      have hmul : (r * r) * (r * r) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hge hge
      have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hassoc : r * r * r * r = (r * r) * (r * r) := by rw [Nat.mul_assoc]
      omega
  have hsq2 : Nat.sqrt (Nat.sqrt n) < r := by
    by_cases h : Nat.sqrt (Nat.sqrt n) < r
    · exact h
    · exfalso
      have hge : r ≤ Nat.sqrt (Nat.sqrt n) := by omega
      have hmul : r * r ≤ Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) := Nat.mul_le_mul hge hge
      have hle : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
      omega
  have hbound : gkBound n ≤ (r + 1) * (r + 1) := by
    unfold gkBound
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

structure GKCurveWitness (n q : Nat) : Prop where
  hasse_and_order : ∀ p : Nat, IsPrime p → p ∣ n →
    ∃ m_p : Nat, 0 < m_p ∧ m_p ≤ hasseUpper p ∧ q ∣ m_p

theorem goldwasser_kilian_prime {n q : Nat}
    (hn : n ≥ 2) (_hq_prime : IsPrime q) (hq_gt : q > gkBound n)
    (hwit : GKCurveWitness n q) : IsPrime n := by
  apply Classical.byContradiction
  intro hcomp
  rcases exists_prime_factor_sq_le hn hcomp with ⟨p, hp, hpn, hpsq⟩
  rcases hwit.hasse_and_order p hp hpn with ⟨m_p, hm_pos, hm_hasse, hq_dvd⟩
  have hq_le_m : q ≤ m_p := Nat.le_of_dvd hm_pos hq_dvd
  have hhasse_le : hasseUpper p ≤ gkBound n := hasseUpper_le_gkBound hpsq
  omega

inductive ECPPChain : Nat → Prop where
  | base {n : Nat} (hp : IsPrime n) : ECPPChain n
  | step {n q : Nat} (hn : n ≥ 2) (hq_gt : q > gkBound n)
      (hwit : GKCurveWitness n q) (hsub : ECPPChain q) : ECPPChain n

theorem ecpp_chain_sound {n : Nat} (hc : ECPPChain n) : IsPrime n := by
  induction hc with
  | base hp => exact hp
  | step hn hq_gt hwit _ ih => exact goldwasser_kilian_prime hn ih hq_gt hwit

/-! ### 4. CPS-Forced 2-Level `Nat.rec` Projective Elliptic-Curve Arithmetic (`5,248` Bits) -/

structure ProjPoint where
  x : Nat
  y : Nat
  z : Nat

def projInf : ProjPoint := ⟨0, 1, 0⟩

@[inline] def forceNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  cond (Nat.ble x 0) (k 0) (k x)

@[inline] def forcePoint {α : Type} (P : ProjPoint) (k : ProjPoint → α) : α :=
  forceNat P.x fun x =>
  forceNat P.y fun y =>
  forceNat P.z fun z =>
  k ⟨x, y, z⟩

theorem forceNat_eq {α : Type} (x : Nat) (k : Nat → α) : forceNat x k = k x := by
  cases x <;> rfl

theorem forcePoint_eq {α : Type} (P : ProjPoint) (k : ProjPoint → α) :
    forcePoint P k = k P := by
  cases P with
  | mk x y z =>
    unfold forcePoint
    rw [forceNat_eq, forceNat_eq, forceNat_eq]

def modSub (a b n : Nat) : Nat :=
  Nat.mod (Nat.sub (Nat.add a n) (Nat.mod b n)) n

def curveDisc (n a b : Nat) : Nat :=
  let am := Nat.mod a n
  let bm := Nat.mod b n
  Nat.mod (Nat.add (Nat.mul 4 (Nat.mod (Nat.mul (Nat.mod (Nat.mul am am) n) am) n))
                   (Nat.mul 27 (Nat.mod (Nat.mul bm bm) n))) n

def onCurveProj (n a b : Nat) (P : ProjPoint) : Bool :=
  let lhs := Nat.mod (Nat.mul (Nat.mod (Nat.mul P.y P.y) n) P.z) n
  let x3  := Nat.mod (Nat.mul (Nat.mod (Nat.mul P.x P.x) n) P.x) n
  let z2  := Nat.mod (Nat.mul P.z P.z) n
  let z3  := Nat.mod (Nat.mul z2 P.z) n
  let rhs := Nat.mod (Nat.add (Nat.add x3 (Nat.mul (Nat.mod a n) (Nat.mod (Nat.mul P.x z2) n)))
                              (Nat.mul (Nat.mod b n) z3)) n
  Nat.beq lhs rhs

def projDouble (n a : Nat) (P : ProjPoint) : ProjPoint :=
  cond (Bool.or (Nat.beq (Nat.mod P.z n) 0) (Nat.beq (Nat.mod P.y n) 0)) projInf
    (let w  := Nat.mod (Nat.add (Nat.mul (Nat.mod a n) (Nat.mod (Nat.mul P.z P.z) n))
                                (Nat.mul 3 (Nat.mod (Nat.mul P.x P.x) n))) n
     let s  := Nat.mod (Nat.mul P.y P.z) n
     let b' := Nat.mod (Nat.mul (Nat.mod (Nat.mul P.x P.y) n) s) n
     let h  := modSub (Nat.mod (Nat.mul w w) n) (Nat.mod (Nat.mul 8 b') n) n
     let x3 := Nat.mod (Nat.mul (Nat.mod (Nat.mul 2 h) n) s) n
     let y3 := modSub (Nat.mod (Nat.mul w (modSub (Nat.mod (Nat.mul 4 b') n) h n)) n)
                      (Nat.mod (Nat.mul (Nat.mod (Nat.mul 8 (Nat.mod (Nat.mul P.y P.y) n)) n)
                                        (Nat.mod (Nat.mul s s) n)) n) n
     let z3 := Nat.mod (Nat.mul (Nat.mod (Nat.mul 8 (Nat.mod (Nat.mul s s) n)) n) s) n
     ⟨x3, y3, z3⟩)

def projAdd (n a : Nat) (P Q : ProjPoint) : ProjPoint :=
  cond (Nat.beq (Nat.mod P.z n) 0) Q
    (cond (Nat.beq (Nat.mod Q.z n) 0) P
      (let u1 := Nat.mod (Nat.mul Q.y P.z) n
       let u2 := Nat.mod (Nat.mul P.y Q.z) n
       let v1 := Nat.mod (Nat.mul Q.x P.z) n
       let v2 := Nat.mod (Nat.mul P.x Q.z) n
       cond (Nat.beq v1 v2)
         (cond (Nat.beq u1 u2) (projDouble n a P) projInf)
         (let u   := modSub u1 u2 n
          let v   := modSub v1 v2 n
          let w   := Nat.mod (Nat.mul P.z Q.z) n
          let v2' := Nat.mod (Nat.mul v v) n
          let v3  := Nat.mod (Nat.mul v2' v) n
          let a'  := modSub (modSub (Nat.mod (Nat.mul (Nat.mod (Nat.mul u u) n) w) n) v3 n)
                            (Nat.mod (Nat.mul (Nat.mod (Nat.mul 2 v2') n) v2) n) n
          let x3  := Nat.mod (Nat.mul v a') n
          let y3  := modSub (Nat.mod (Nat.mul u (modSub (Nat.mod (Nat.mul v2' v2) n) a' n)) n)
                            (Nat.mod (Nat.mul v3 u2) n) n
          let z3  := Nat.mod (Nat.mul v3 w) n
          ⟨x3, y3, z3⟩)))

def projMulInner (n a : Nat) (cont : Nat → ProjPoint → ProjPoint → ProjPoint) (fuel : Nat) :
    Nat → ProjPoint → ProjPoint → ProjPoint :=
  Nat.rec
    (fun k acc cur => cont k acc cur)
    (fun _ ih k acc cur =>
      cond (Nat.beq k 0) (cont 0 acc cur)
        (let acc1 := cond (Nat.beq (Nat.land k 1) 1) (projAdd n a acc cur) acc
         let cur1 := projDouble n a cur
         let k1   := Nat.shiftRight k 1
         forceNat k1 fun kf =>
         forcePoint acc1 fun accf =>
         forcePoint cur1 fun curf =>
         ih kf accf curf))
    fuel

def projMulOuter (n a : Nat) (fuel : Nat) : Nat → ProjPoint → ProjPoint → ProjPoint :=
  Nat.rec
    (fun _ acc _ => acc)
    (fun _ ih k acc cur =>
      cond (Nat.beq k 0) acc
        (projMulInner n a ih 32 k acc cur))
    fuel

/-- `164 × 32 = 5,248` bits (> 5,078 bits for all 1,529-digit Primo certificates). -/
def projMul5248 (n a k : Nat) (P : ProjPoint) : ProjPoint :=
  projMulOuter n a 164 k projInf P

/-- Pure-kernel executable ECPP step check with Bézout inverse witnesses `invDisc`, `invQz`. -/
def checkECPPStepFast (n a b m q x y r invDisc invQz : Nat) : Bool :=
  let s := Nat.div m q
  let disc := curveDisc n a b
  let P : ProjPoint := ⟨Nat.mod x n, Nat.mod y n, 1⟩
  forcePoint (projMul5248 n a s P) fun Q =>
  forcePoint (projMul5248 n a q Q) fun R =>
  Bool.and (Nat.ble 2 n)
  (Bool.and (Nat.beq (Nat.mul q s) m)
  (Bool.and (Nat.ble (Nat.add n 1) (Nat.mul (Nat.mul (Nat.mul r r) r) r))
  (Bool.and (Nat.ble (Nat.add (Nat.mul (Nat.add r 1) (Nat.add r 1)) 1) q)
  (Bool.and (Nat.beq (Nat.mod (Nat.mul disc invDisc) n) 1)
  (Bool.and (onCurveProj n a b P)
  (Bool.and (Nat.beq (Nat.mod (Nat.mul Q.z invQz) n) 1)
            (Nat.beq (Nat.mod R.z n) 0)))))))

/-- Soundness decomposition of `checkECPPStepFast = true` into exact mathematical invariants. -/
theorem checkECPPStepFast_props {n a b m q x y r invDisc invQz : Nat}
    (h : checkECPPStepFast n a b m q x y r invDisc invQz = true) :
    n ≥ 2 ∧
    q * (m / q) = m ∧
    gkBound n < q ∧
    Nat.Coprime (curveDisc n a b) n ∧
    onCurveProj n a b ⟨x % n, y % n, 1⟩ = true ∧
    Nat.Coprime (projMul5248 n a (m / q) ⟨x % n, y % n, 1⟩).z n ∧
    (projMul5248 n a q (projMul5248 n a (m / q) ⟨x % n, y % n, 1⟩)).z % n = 0 := by
  unfold checkECPPStepFast at h
  rw [forcePoint_eq, forcePoint_eq] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨hge2, hqs, hr4, hrq, hdisc, hon, hqz, hrz⟩
  change n + 1 ≤ r * r * r * r at hr4
  change (r + 1) * (r + 1) + 1 ≤ q at hrq
  change (curveDisc n a b * invDisc) % n = 1 at hdisc
  change ((projMul5248 n a (m / q) ⟨x % n, y % n, 1⟩).z * invQz) % n = 1 at hqz
  change (projMul5248 n a q (projMul5248 n a (m / q) ⟨x % n, y % n, 1⟩)).z % n = 0 at hrz
  have hn2 : n ≥ 2 := hge2
  have hgk : gkBound n < q := gkBound_lt_of_poly (r := r) (by omega) (by omega)
  have hcop_disc : Nat.Coprime (curveDisc n a b) n := coprime_of_mul_mod_eq_one hn2 hdisc
  have hcop_qz : Nat.Coprime (projMul5248 n a (m / q) ⟨x % n, y % n, 1⟩).z n :=
    coprime_of_mul_mod_eq_one hn2 hqz
  exact ⟨hn2, hqs, hgk, hcop_disc, hon, hcop_qz, hrz⟩

/-- Explicit classical Hasse–Weil & Goldwasser–Kilian elliptic-curve reduction principle
    (Hasse 1933, Goldwasser–Kilian 1986, Atkin–Morain 1993):
    For a smooth projective curve `E : Y²Z = X³ + aXZ² + bZ³` over `ℤ/nℤ` (`gcd(4a³+27b², n) = 1`)
    with point `P = (x : y : 1)` on `E`, `Q = (m/q)·P` invertible in `Z` (`gcd(Q.z, n) = 1`),
    and `q·Q = O (mod n)` for prime `q`, every prime `p ∣ n` has `#E(𝔽_p) ≤ p + 1 + 2√p`
    divisible by `q`. Stated as an explicit `Prop` (never a custom `axiom`). -/
def HasseWeilReduction : Prop :=
  ∀ (n a b m q x y r invDisc invQz : Nat),
    IsPrime q →
    checkECPPStepFast n a b m q x y r invDisc invQz = true →
    GKCurveWitness n q

/-- Inductive chain of kernel-verified ECPP certificate steps from candidate `n` down to `base`. -/
inductive VerifiedECPPSteps : Nat → Nat → Prop where
  | refl (b : Nat) : VerifiedECPPSteps b b
  | cons {n a b m q x y r invDisc invQz base : Nat}
      (hstep : checkECPPStepFast n a b m q x y r invDisc invQz = true)
      (hrest : VerifiedECPPSteps q base) :
      VerifiedECPPSteps n base

theorem verifiedECPPSteps_trans {n mid base : Nat}
    (h1 : VerifiedECPPSteps n mid) (h2 : VerifiedECPPSteps mid base) :
    VerifiedECPPSteps n base := by
  induction h1 with
  | refl _ => exact h2
  | cons hstep _ ih => exact VerifiedECPPSteps.cons hstep (ih h2)

theorem ecppChain_of_verifiedECPPSteps {n base : Nat}
    (hhw : HasseWeilReduction)
    (hsteps : VerifiedECPPSteps n base)
    (hbase : IsPrime base) : ECPPChain n := by
  induction hsteps with
  | refl _ => exact ECPPChain.base hbase
  | cons hstep _ ih =>
    have hq_chain : ECPPChain _ := ih hbase
    have hq_prime : IsPrime _ := ecpp_chain_sound hq_chain
    have hprops := checkECPPStepFast_props hstep
    exact ECPPChain.step hprops.1 hprops.2.2.1 (hhw _ _ _ _ _ _ _ _ _ _ hq_prime hstep) hq_chain

theorem prime_of_verifiedECPPSteps {n base : Nat}
    (hhw : HasseWeilReduction)
    (hsteps : VerifiedECPPSteps n base)
    (hbase : IsPrime base) : IsPrime n :=
  ecpp_chain_sound (ecppChain_of_verifiedECPPSteps hhw hsteps hbase)

/-! ### 5. 2D Trial-Division Prover for Small Primes & Factor Primes -/

def checkNoDiv (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else checkNoDiv n f (d + 1)

private theorem no_div_of_checkNoDiv {n f d : Nat} (hd : d ≥ 2)
    (h : checkNoDiv n f d = true) :
    ∀ k, d ≤ k → k < d + f → k * k ≤ n → ¬ (k ∣ n) := by
  induction f generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ f ih =>
    intro k hk1 hk2 hksq hdvd
    unfold checkNoDiv at h
    split at h
    · rename_i hgt
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · split at h
      · cases h
      · rename_i hmod
        have hnz : n % d ≠ 0 := by intro hz; exact hmod (by simp [hz])
        by_cases hkd : k = d
        · subst hkd; exact hnz (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        · exact ih (by omega) h k (by omega) (by omega) hksq hdvd

def checkNoDiv2D (n step : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | outer + 1, d =>
    if d * d > n then true
    else checkNoDiv n step d && checkNoDiv2D n step outer (d + step)

private theorem no_div_of_checkNoDiv2D {n step outer d : Nat} (hd : d ≥ 2)
    (h : checkNoDiv2D n step outer d = true) (hf : (d + outer * step) * (d + outer * step) > n) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction outer generalizing d with
  | zero =>
    intro k hk1 hk2
    have hsq : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
    simp only [Nat.zero_mul, Nat.add_zero] at hf
    omega
  | succ o ih =>
    intro k hk1 hk2 hdvd
    unfold checkNoDiv2D at h
    split at h
    · rename_i hgt
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp only [Bool.and_eq_true] at h
      rcases h with ⟨h1, h2⟩
      by_cases hlt : k < d + step
      · exact no_div_of_checkNoDiv hd h1 k hk1 hlt hk2 hdvd
      · have hf' : (d + step + o * step) * (d + step + o * step) > n := by
          have hmul : (o + 1) * step = step + o * step := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have : d + step + o * step = d + (o + 1) * step := by omega
          rw [this]; exact hf
        exact ih (by omega) h2 hf' k (by omega) hk2 hdvd

theorem prime_of_checkNoDiv2D {n step outer : Nat} (hn : n ≥ 2)
    (h : checkNoDiv2D n step outer 2 = true)
    (hf : (2 + outer * step) * (2 + outer * step) > n) : IsPrime n := by
  apply Classical.byContradiction
  intro hcomp
  rcases exists_prime_factor_sq_le hn hcomp with ⟨p, hp, hpn, hpsq⟩
  exact no_div_of_checkNoDiv2D (by omega) h hf p hp.1 hpsq hpn

/-! ### 6. Fermat's Little Theorem & 64-Bit Pocklington Primality Prover -/

private def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_gt : ∀ n k, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_gt n k (by omega), choose_gt n (k + 1) (by omega)]

private theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose]
    rw [choose_self n, choose_gt n (n + 1) (by omega)]

private theorem choose_one : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_one n]
    omega

private theorem mul_choose_eq : ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have h1 : choose (n + 2) 1 = n + 2 := choose_one (n + 2)
    have h2 : choose (n + 1) 0 = 1 := rfl
    rw [h1, h2]; omega
  | n + 1, k + 1 => by
    have ih1 := mul_choose_eq n k
    have ih2 := mul_choose_eq n (k + 1)
    have hrec : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    have hrec2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [hrec, Nat.mul_add]
    have hleft : (k + 2) * choose (n + 1) (k + 1) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [hleft, ih1, ih2, hrec2]
    have hright : (n + 2) * (choose n k + choose n (k + 1)) =
        (n + 1) * choose n k + (n + 1) * choose n (k + 1) + (choose n k + choose n (k + 1)) := by
      rw [show n + 2 = (n + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    rw [hright]; omega

private theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ choose p k := by
  have hp1 : p ≥ 1 := by have := hp.1; omega
  have heq : k * choose p k = p * choose (p - 1) (k - 1) := by
    have h := mul_choose_eq (p - 1) (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : p - 1 + 1 = p := by omega
    rwa [h1, h2] at h
  have hdvd : p ∣ k * choose p k := ⟨choose (p - 1) (k - 1), heq⟩
  rcases dvd_of_prime_dvd_mul hp hdvd with hpk | hpc
  · exfalso; have hle := Nat.le_of_dvd (by omega) hpk; omega
  · exact hpc

private def binSum (a n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => binSum a n k + choose n k * a ^ k

private theorem binSum_succ_n (a n : Nat) : ∀ k, k ≤ n + 1 →
    binSum a (n + 1) (k + 1) = binSum a n (k + 1) + a * binSum a n k
  | 0, _ => by simp [binSum, choose]
  | k + 1, hk => by
    have ih := binSum_succ_n a n k (by omega)
    have h1 : binSum a (n + 1) (k + 2) = binSum a (n + 1) (k + 1) + choose (n + 1) (k + 1) * a ^ (k + 1) := rfl
    have h2 : binSum a n (k + 2) = binSum a n (k + 1) + choose n (k + 1) * a ^ (k + 1) := rfl
    have h3 : binSum a n (k + 1) = binSum a n k + choose n k * a ^ k := rfl
    have hch : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [h1, ih, h2, h3, hch, Nat.add_mul, Nat.mul_add]
    have hpow : a * (choose n k * a ^ k) = choose n k * a ^ (k + 1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm a (choose n k), Nat.mul_assoc, Nat.mul_comm a (a ^ k)]
    omega

private theorem add_one_pow_eq_binSum (a n : Nat) : (a + 1) ^ n = binSum a n (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (a + 1) ^ (n + 1) = (a + 1) ^ n + a * (a + 1) ^ n := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((a + 1) ^ n) a]; omega
    rw [h1, ih, binSum_succ_n a n (n + 1) (Nat.le_refl _)]
    have hlast : binSum a n (n + 2) = binSum a n (n + 1) + choose n (n + 1) * a ^ (n + 1) := rfl
    rw [hlast, choose_gt n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero]
    omega

private def midBinSum (a p : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => midBinSum a p (k + 1) + choose p (k + 1) * a ^ (k + 1)

private theorem dvd_midBinSum {p : Nat} (hp : IsPrime p) (a : Nat) :
    ∀ k, k ≤ p → p ∣ midBinSum a p k
  | 0, _ => Nat.dvd_zero p
  | 1, _ => Nat.dvd_zero p
  | k + 2, hk => by
    have h1 : midBinSum a p (k + 2) = midBinSum a p (k + 1) + choose p (k + 1) * a ^ (k + 1) := rfl
    rw [h1]
    exact Nat.dvd_add (dvd_midBinSum hp a (k + 1) (by omega))
      (Nat.dvd_trans (prime_dvd_choose hp (by omega) (by omega)) (Nat.dvd_mul_right _ _))

private theorem binSum_eq_ends_add_mid (a p : Nat) (hp : 2 ≤ p) :
    binSum a p (p + 1) = 1 + midBinSum a p p + a ^ p := by
  have hlast : binSum a p (p + 1) = binSum a p p + choose p p * a ^ p := rfl
  rw [hlast, choose_self, Nat.one_mul]
  have hmid : ∀ k, 1 ≤ k → binSum a p k = 1 + midBinSum a p k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [binSum, midBinSum, choose]
      | succ k =>
        have h1 : binSum a p (k + 2) = binSum a p (k + 1) + choose p (k + 1) * a ^ (k + 1) := rfl
        have h2 : midBinSum a p (k + 2) = midBinSum a p (k + 1) + choose p (k + 1) * a ^ (k + 1) := rfl
        rw [h1, h2, ih (by omega), Nat.add_assoc]
  rw [hmid p (by omega)]

theorem fermat_little {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero => rw [Nat.zero_pow (by have := hp.1; omega)]
  | succ a ih =>
    rw [add_one_pow_eq_binSum, binSum_eq_ends_add_mid a p hp.1]
    rcases dvd_midBinSum hp a p (Nat.le_refl p) with ⟨q, hq⟩
    rw [hq]
    have heq : 1 + p * q + a ^ p = (a ^ p + 1) + p * q := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little_coprime {p a : Nat} (hp : IsPrime p) (hcop : Nat.Coprime a p) :
    a ^ (p - 1) % p = 1 := by
  have hp1 : p ≥ 2 := hp.1
  have hfl : a ^ p % p = a % p := fermat_little hp a
  have hpow : a ^ p = a * a ^ (p - 1) := by
    have hpeq : p = (p - 1) + 1 := by omega
    calc a ^ p = a ^ ((p - 1) + 1) := by rw [← hpeq]
      _ = a ^ (p - 1) * a := Nat.pow_succ a (p - 1)
      _ = a * a ^ (p - 1) := Nat.mul_comm _ _
  have hpos : 1 ≤ a ^ (p - 1) := by
    by_cases ha0 : a = 0
    · subst ha0; simp [Nat.Coprime] at hcop; omega
    · exact Nat.one_le_pow _ _ (by omega)
  have hdvd : p ∣ (a * a ^ (p - 1) - a) := by
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [← hpow]; exact hfl
  have hfac : a * a ^ (p - 1) - a = a * (a ^ (p - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfac] at hdvd
  have hcop' : Nat.Coprime p a := Nat.Coprime.symm hcop
  have hdvd1 : p ∣ (a ^ (p - 1) - 1) := Nat.Coprime.dvd_of_dvd_mul_left hcop' hdvd
  rcases hdvd1 with ⟨k, hk⟩
  have heq : a ^ (p - 1) = 1 + p * k := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem pow_mul_pred_mod_prime {p g k : Nat} (hp : IsPrime p) (hcop : Nat.Coprime g p) :
    g ^ ((p - 1) * k) % p = 1 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hp.1]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, fermat_little_coprime hp hcop]
    simp [Nat.mod_eq_of_lt hp.1]

def modPowAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp = 0 then 1 % m
    else
      let half := modPowAux fuel base (exp / 2) m
      let sq := (half * half) % m
      if exp % 2 = 0 then sq else (sq * (base % m)) % m

def modPow64 (base exp m : Nat) : Nat := modPowAux 64 base exp m

theorem modPowAux_eq : ∀ (fuel base exp m : Nat), exp < 2 ^ fuel →
    modPowAux fuel base exp m = base ^ exp % m
  | 0, _, exp, _, hlt => by
    have h0 : exp = 0 := by simp at hlt; omega
    subst h0; simp [modPowAux]
  | fuel + 1, base, exp, m, hlt => by
    unfold modPowAux
    by_cases h0 : exp = 0
    · subst h0; simp
    · simp only [h0, ite_false]
      have hhalf_lt : exp / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        omega
      rw [modPowAux_eq fuel base (exp / 2) m hhalf_lt]
      have hsq : (base ^ (exp / 2) % m * (base ^ (exp / 2) % m)) % m =
          base ^ (2 * (exp / 2)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add]
        congr 2; omega
      rw [hsq]
      by_cases heven : exp % 2 = 0
      · simp only [heven, ite_true]; congr 2; omega
      · simp only [heven, ite_false]
        rw [← Nat.mul_mod, ← Nat.pow_succ]
        congr 2; omega

theorem modPow64_eq (base exp m : Nat) (hlt : exp < 2 ^ 64) :
    modPow64 base exp m = base ^ exp % m :=
  modPowAux_eq 64 base exp m hlt

theorem gcd_sub_one_eq_modPow64 (a e m : Nat) (hm : m ≥ 2) (hlt : e < 2 ^ 64)
    (hpos : modPow64 a e m ≥ 1) :
    Nat.gcd (a ^ e - 1) m = Nat.gcd (modPow64 a e m - 1) m := by
  have hmp : modPow64 a e m = a ^ e % m := modPow64_eq a e m hlt
  have hmod_ge : a ^ e % m ≥ 1 := hmp ▸ hpos
  have hmod_lt : a ^ e % m < m := Nat.mod_lt _ (by omega)
  have hdiv : a ^ e = m * (a ^ e / m) + a ^ e % m := (Nat.div_add_mod (a ^ e) m).symm
  have hsub : a ^ e - 1 = m * (a ^ e / m) + (a ^ e % m - 1) := by omega
  have hsub_mod : (a ^ e - 1) % m = a ^ e % m - 1 := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.gcd_comm (a ^ e - 1) m, Nat.gcd_rec, hsub_mod, ← hmp]

theorem pow_mod_dvd {a k m p : Nat} (hpm : p ∣ m) (h : a ^ k % m = 1) (hp : p ≥ 2) :
    a ^ k % p = 1 := by
  by_cases hm0 : m = 0
  · subst hm0; rw [Nat.mod_zero] at h; rw [h, Nat.mod_eq_of_lt (by omega)]
  · have hm_pos : m > 0 := Nat.pos_of_ne_zero hm0
    have hge : a ^ k ≥ 1 := by
      by_cases hk0 : a ^ k = 0
      · rw [hk0, Nat.zero_mod] at h; omega
      · omega
    have hdvd_m : m ∣ (a ^ k - 1) := by
      apply Nat.dvd_of_mod_eq_zero
      apply Nat.sub_mod_eq_zero_of_mod_eq
      have hle := Nat.le_of_dvd hm_pos hpm
      rw [h, Nat.mod_eq_of_lt (by omega)]
    rcases Nat.dvd_trans hpm hdvd_m with ⟨c, hc⟩
    have heq : a ^ k = 1 + p * c := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem minOrder_dvd {p a d m : Nat} (hp : p ≥ 2) (hd_pos : d ≥ 1)
    (hd_pow : a ^ d % p = 1)
    (hd_min : ∀ k, 1 ≤ k → k < d → a ^ k % p ≠ 1)
    (hm_pow : a ^ m % p = 1) : d ∣ m := by
  have hdiv : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
  have hpow_q : a ^ (d * (m / d)) % p = 1 := by
    clear hdiv hm_pow hd_min
    induction (m / d) with
    | zero => simp [Nat.mod_eq_of_lt hp]
    | succ q ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hd_pow]
      simp [Nat.mod_eq_of_lt hp]
  have hrem_pow : a ^ (m % d) % p = 1 := by
    have h1 : a ^ m % p = (a ^ (d * (m / d)) % p * (a ^ (m % d) % p)) % p := by
      calc a ^ m % p = a ^ (d * (m / d) + m % d) % p := by rw [← hdiv]
        _ = (a ^ (d * (m / d)) * a ^ (m % d)) % p := by rw [Nat.pow_add]
        _ = (a ^ (d * (m / d)) % p * (a ^ (m % d) % p)) % p := Nat.mul_mod _ _ _
    rw [hm_pow, hpow_q, Nat.one_mul, Nat.mod_mod] at h1
    exact h1.symm
  have hrem_zero : m % d = 0 := by
    by_cases hr : m % d = 0
    · exact hr
    · exfalso; exact hd_min (m % d) (by omega) (Nat.mod_lt m (by omega)) hrem_pow
  exact Nat.dvd_of_mod_eq_zero hrem_zero

private theorem exists_minOrder {p a e : Nat} (he : e ≥ 1) (hpow : a ^ e % p = 1) :
    ∃ d : Nat, 1 ≤ d ∧ a ^ d % p = 1 ∧ ∀ k, 1 ≤ k → k < d → a ^ k % p ≠ 1 := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases hmin : ∀ k, 1 ≤ k → k < e → a ^ k % p ≠ 1
    · exact ⟨e, he, hpow, hmin⟩
    · have hex : ∃ k, 1 ≤ k ∧ k < e ∧ a ^ k % p = 1 := by
        apply Classical.byContradiction
        intro hno; apply hmin; intro k hk1 hke hkpow; exact hno ⟨k, hk1, hke, hkpow⟩
      rcases hex with ⟨k, hk1, hke, hkpow⟩
      exact ih k hke hk1 hkpow

private theorem prime_dvd_factor_pred {n p q a : Nat}
    (hn : n ≥ 2) (hp : IsPrime p) (hpn : p ∣ n)
    (hq : IsPrime q) (hqn : q ∣ (n - 1))
    (hfermat : a ^ (n - 1) % n = 1)
    (hgcd : Nat.gcd (a ^ ((n - 1) / q) - 1) n = 1) :
    q ∣ (p - 1) := by
  have hfermat_p : a ^ (n - 1) % p = 1 := pow_mod_dvd hpn hfermat hp.1
  have hcop_ap : Nat.Coprime a p := by
    have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 _ hd with h1 | h2
    · rw [Nat.gcd_comm] at h1; exact h1
    · exfalso
      have hpa : p ∣ a := h2 ▸ Nat.gcd_dvd_right p a
      have hpa_pow : p ∣ a ^ (n - 1) := by
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_trans hpa (Nat.dvd_mul_left a _)
      have hmod0 : a ^ (n - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hpa_pow
      omega
  rcases exists_minOrder (show n - 1 ≥ 1 by omega) hfermat_p with ⟨d, hd1, hdpow, hdmin⟩
  have hd_dvd_n1 : d ∣ (n - 1) := minOrder_dvd hp.1 hd1 hdpow hdmin hfermat_p
  have hd_dvd_p1 : d ∣ (p - 1) :=
    minOrder_dvd hp.1 hd1 hdpow hdmin (fermat_little_coprime hp hcop_ap)
  have hnot_one : a ^ ((n - 1) / q) % p ≠ 1 := by
    intro h1
    have hge : a ^ ((n - 1) / q) ≥ 1 := by
      by_cases h0 : a ^ ((n - 1) / q) = 0
      · rw [h0, Nat.zero_mod] at h1; omega
      · omega
    have hpdvd_sub : p ∣ (a ^ ((n - 1) / q) - 1) := by
      apply Nat.dvd_of_mod_eq_zero
      apply Nat.sub_mod_eq_zero_of_mod_eq
      rw [h1, Nat.mod_eq_of_lt hp.1]
    have hpdvd_g : p ∣ Nat.gcd (a ^ ((n - 1) / q) - 1) n := Nat.dvd_gcd hpdvd_sub hpn
    rw [hgcd] at hpdvd_g
    have := Nat.le_of_dvd (by decide) hpdvd_g
    have := hp.1; omega
  have hd_not_dvd_quot : ¬ d ∣ ((n - 1) / q) := by
    intro ⟨k, hk⟩
    have : a ^ (d * k) % p = 1 := by
      clear hk hnot_one hgcd hfermat hfermat_p hd_dvd_n1 hd_dvd_p1 hdmin
      induction k with
      | zero => simp [Nat.mod_eq_of_lt hp.1]
      | succ k ih =>
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hdpow]
        simp [Nat.mod_eq_of_lt hp.1]
    rw [← hk] at this
    exact hnot_one this
  have hqd : q ∣ d := by
    by_cases hqd' : q ∣ d
    · exact hqd'
    · exfalso
      have hcop : Nat.Coprime d q := by
        have hgcd_q : Nat.gcd q d ∣ q := Nat.gcd_dvd_left q d
        rcases hq.2 _ hgcd_q with h1 | h2
        · rw [Nat.gcd_comm] at h1; exact h1
        · exfalso; exact hqd' (h2 ▸ Nat.gcd_dvd_right q d)
      have hmul_eq : n - 1 = q * ((n - 1) / q) := (Nat.mul_div_cancel' hqn).symm
      rw [hmul_eq] at hd_dvd_n1
      exact hd_not_dvd_quot (Nat.Coprime.dvd_of_dvd_mul_left hcop hd_dvd_n1)
  exact Nat.dvd_trans hqd hd_dvd_p1

/-- 64-bit Pocklington Primality Theorem with verified `modPow64` witnesses (`n < 2^64`). -/
theorem pocklington_modPow64 (n a : Nat) (qs : List Nat)
    (hn : n ≥ 2)
    (hlt : n < 2 ^ 64)
    (hqs : ∀ q ∈ qs, IsPrime q)
    (hnodup : qs.Nodup)
    (hF_dvd : prodList qs ∣ (n - 1))
    (hF_sq : prodList qs * prodList qs > n)
    (hfermat : modPow64 a (n - 1) n = 1)
    (hwitness : ∀ q ∈ qs,
      modPow64 a ((n - 1) / q) n ≥ 1 ∧ Nat.gcd (modPow64 a ((n - 1) / q) n - 1) n = 1) :
    IsPrime n := by
  have hfermat' : a ^ (n - 1) % n = 1 := by
    rw [← modPow64_eq a (n - 1) n (by omega)]; exact hfermat
  apply Classical.byContradiction
  intro hcomp
  rcases exists_prime_factor_sq_le hn hcomp with ⟨p, hp, hpn, hpsq⟩
  have hforall : ∀ q ∈ qs, q ∣ (p - 1) := by
    intro q hq_mem
    have hq : IsPrime q := hqs q hq_mem
    have hq_dvd_F : q ∣ prodList qs := by
      clear hF_dvd hF_sq hfermat hfermat' hwitness hcomp p hp hpn hpsq hnodup hqs hq
      induction qs with
      | nil => simp at hq_mem
      | cons r rs ih =>
        simp only [prodList, List.mem_cons] at hq_mem ⊢
        rcases hq_mem with rfl | hmem
        · exact Nat.dvd_mul_right q _
        · exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left _ r)
    have hqn : q ∣ (n - 1) := Nat.dvd_trans hq_dvd_F hF_dvd
    obtain ⟨hpos, hgcd⟩ := hwitness q hq_mem
    have hq_div_lt : (n - 1) / q < 2 ^ 64 := by
      have : (n - 1) / q ≤ n - 1 := Nat.div_le_self _ _
      omega
    have hgcd' : Nat.gcd (a ^ ((n - 1) / q) - 1) n = 1 := by
      rw [gcd_sub_one_eq_modPow64 a ((n - 1) / q) n hn hq_div_lt hpos]; exact hgcd
    exact prime_dvd_factor_pred hn hp hpn hq hqn hfermat' hgcd'
  have hF_dvd_p1 : prodList qs ∣ (p - 1) := prodList_dvd_of_forall_dvd hqs hnodup hforall
  have hF_le : prodList qs ≤ p - 1 := Nat.le_of_dvd (by have := hp.1; omega) hF_dvd_p1
  have hFsq_le : prodList qs * prodList qs ≤ p * p :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ### 7. Unconditional Pure-Kernel Proofs of All Three Primo Format 4 Base Primes -/

def p1BasePrime : Nat := 624267109020031
def p2BasePrime : Nat := 18854809243219
def p3BasePrime : Nat := 17402616680543

private theorem prime_115421 : IsPrime 115421 :=
  prime_of_checkNoDiv2D (step := 20) (outer := 20) (by decide) (by decide) (by decide)

private theorem prime_236287 : IsPrime 236287 :=
  prime_of_checkNoDiv2D (step := 24) (outer := 24) (by decide) (by decide) (by decide)

private theorem prime_173 : IsPrime 173 :=
  prime_of_checkNoDiv2D (step := 14) (outer := 2) (by decide) (by decide) (by decide)

private theorem prime_521 : IsPrime 521 :=
  prime_of_checkNoDiv2D (step := 24) (outer := 2) (by decide) (by decide) (by decide)

private theorem prime_47051 : IsPrime 47051 :=
  prime_of_checkNoDiv2D (step := 16) (outer := 16) (by decide) (by decide) (by decide)

private theorem prime_491 : IsPrime 491 :=
  prime_of_checkNoDiv2D (step := 24) (outer := 2) (by decide) (by decide) (by decide)

private theorem prime_1171057 : IsPrime 1171057 :=
  prime_of_checkNoDiv2D (step := 34) (outer := 34) (by decide) (by decide) (by decide)

/-- Base prime of `p1_cert.txt.primo` (`624,267,109,020,031`, 15 digits, 50 bits).
    Factored part `F = 115421 * 236287 = 27,272,481,827` satisfies `F² > 6.24 × 10¹⁴`. -/
theorem prime_base_p1 : IsPrime p1BasePrime := by
  apply pocklington_modPow64 p1BasePrime 2 [115421, 236287]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_115421
    · exact prime_236287
  · decide
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide

/-- Base prime of `p2_cert.txt.primo` (`18,854,809,243,219`, 14 digits, 45 bits).
    Factored part `F = 173 * 521 * 47051 = 4,240,847,283` satisfies `F² > 1.88 × 10¹³`. -/
theorem prime_base_p2 : IsPrime p2BasePrime := by
  apply pocklington_modPow64 p2BasePrime 2 [173, 521, 47051]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_173
    · exact prime_521
    · exact prime_47051
  · decide
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide

/-- Base prime of `p3_cert.txt.primo` (`17,402,616,680,543`, 14 digits, 44 bits).
    Factored part `F = 491 * 1171057 = 574,988,987` satisfies `F² > 1.74 × 10¹³`. -/
theorem prime_base_p3 : IsPrime p3BasePrime := by
  apply pocklington_modPow64 p3BasePrime 5 [491, 1171057]
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_491
    · exact prime_1171057
  · decide
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide

end SPSP500Verify
