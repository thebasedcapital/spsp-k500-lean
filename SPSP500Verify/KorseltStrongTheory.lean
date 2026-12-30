/-
  SPSP500Verify/KorseltStrongTheory.lean: Pure Lean v4.37.1 (Zero-Mathlib, Zero-sorry)
  Formal theory of:
    1. Korselt's Criterion (`korselt_sufficient` & `carmichael_of_three_primes`)
    2. Pomerance–Selfridge–Wagstaff Strong Probable Primes (`isStrongPSP_iff_of_v2_eq_one`)
    3. Euler Quadratic-Root Witnesses mod `p ≡ 3 (mod 4)` (`euler_pos_mod_prime`, `euler_neg_mod_prime`)
    4. CRT 3-Prime Gluing & Batch Verifier (`strongPSP_of_checkEulerBatch`)
    5. Mixed-Sign Non-Strong-PSP Witness (`not_strongPSP_of_disagree`)
    6. Multiplicativity Lifting & Gap-Free Prime Completeness (`all_bases_strongPSP_of_cover`,
       `all_primes_lt_in_list_of_cover`)
-/

import SPSP500Verify.Core

namespace SPSP500Verify

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-! ### 1. Korselt's Criterion for Carmichael Numbers -/

private theorem pow_mod_prime_of_dvd {p n : Nat} (hp : IsPrime p)
    (hn : 1 ≤ n) (hdvd : (p - 1) ∣ (n - 1)) (a : Nat) :
    a ^ n % p = a % p := by
  rcases hdvd with ⟨k, hk⟩
  have hneq : n = k * (p - 1) + 1 := by
    have : n - 1 = k * (p - 1) := by rw [hk, Nat.mul_comm]
    omega
  rw [hneq]
  clear hk hneq hn n
  induction k with
  | zero => simp
  | succ k ih =>
    have hexp : (k + 1) * (p - 1) + 1 = (p - 1) + (k * (p - 1) + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hexp, Nat.pow_add]
    calc (a ^ (p - 1) * a ^ (k * (p - 1) + 1)) % p
        = ((a ^ (p - 1) % p) * (a ^ (k * (p - 1) + 1) % p)) % p := Nat.mul_mod _ _ _
      _ = ((a ^ (p - 1) % p) * (a % p)) % p := by rw [ih]
      _ = (a ^ (p - 1) * a) % p := (Nat.mul_mod _ _ _).symm
      _ = a ^ ((p - 1) + 1) % p := by rw [Nat.pow_succ]
      _ = a ^ p % p := by congr 2; have := hp.1; omega
      _ = a % p := fermat_little hp a

/-- Korselt's Criterion (Sufficiency): any squarefree product of ≥ 2 primes `ps`
    such that `(p - 1) ∣ (prodList ps - 1)` for every `p ∈ ps` is a Carmichael number. -/
theorem korselt_sufficient (ps : List Nat)
    (hps : ∀ p ∈ ps, IsPrime p)
    (hnodup : ps.Nodup)
    (hlen : ps.length ≥ 2)
    (hkorselt : ∀ p ∈ ps, (p - 1) ∣ (prodList ps - 1)) :
    IsCarmichael (prodList ps) := by
  have hn_ge_2 : prodList ps ≥ 2 := by
    cases ps with
    | nil => simp at hlen
    | cons p qs =>
      simp only [prodList]
      have hp : p ≥ 2 := (hps p (by simp)).1
      have hqs : 1 ≤ prodList qs := prodList_pos (fun x hx => hps x (by simp [hx]))
      calc 2 ≤ p := hp
        _ = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * prodList qs := Nat.mul_le_mul_left p hqs
  have hnot_prime : ¬ IsPrime (prodList ps) := by
    cases ps with
    | nil => simp at hlen
    | cons p qs =>
      cases qs with
      | nil => simp at hlen
      | cons q rs =>
        intro hprime
        have hp : IsPrime p := hps p (by simp)
        have hq : IsPrime q := hps q (by simp)
        have hrs : 1 ≤ prodList rs := prodList_pos (fun x hx => hps x (by simp [hx]))
        have hdvd : p ∣ p * (q * prodList rs) := Nat.dvd_mul_right p _
        rcases hprime.2 p hdvd with h1 | h2
        · have := hp.1; omega
        · have hgt : 2 ≤ q * prodList rs := by
            calc 2 ≤ q := hq.1
              _ = q * 1 := (Nat.mul_one q).symm
              _ ≤ q * prodList rs := Nat.mul_le_mul_left q hrs
          have hlt : p < p * (q * prodList rs) :=
            calc p = p * 1 := (Nat.mul_one p).symm
              _ < p * (q * prodList rs) :=
                Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.1; omega)
          exact Nat.ne_of_lt hlt h2
  refine ⟨hn_ge_2, hnot_prime, fun a => ?_⟩
  have hle : a ≤ a ^ prodList ps := by
    by_cases ha : a = 0
    · subst ha; exact Nat.zero_le _
    · have : a ^ 1 ≤ a ^ prodList ps := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
  have hforall : ∀ p ∈ ps, p ∣ (a ^ prodList ps - a) := by
    intro p hp_mem
    have hmod := pow_mod_prime_of_dvd (hps p hp_mem) (by omega) (hkorselt p hp_mem) a
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
  have hmod_zero : (a ^ prodList ps - a) % prodList ps = 0 :=
    Nat.mod_eq_zero_of_dvd (prodList_dvd_of_forall_dvd hps hnodup hforall)
  have heq : a ^ prodList ps = (a ^ prodList ps - a) + a := (Nat.sub_add_cancel hle).symm
  rw [heq, Nat.add_mod, hmod_zero, Nat.zero_add, Nat.mod_mod]

private theorem nodup_three {p1 p2 p3 : Nat} (h12 : p1 < p2) (h23 : p2 < p3) :
    [p1, p2, p3].Nodup := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; omega
  · intro x hx; cases hx

/-- Specialized 3-factor Korselt wrapper for `n = p1 * p2 * p3` with quotient witnesses `k1, k2, k3`. -/
theorem carmichael_of_three_primes {p1 p2 p3 n k1 k2 k3 : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3)
    (h12 : p1 < p2) (h23 : p2 < p3)
    (hprod : p1 * p2 * p3 = n)
    (hk1 : (p1 - 1) * k1 = n - 1)
    (hk2 : (p2 - 1) * k2 = n - 1)
    (hk3 : (p3 - 1) * k3 = n - 1) :
    IsCarmichael n := by
  have hplist : prodList [p1, p2, p3] = n := by
    simp only [prodList, Nat.mul_one]
    rw [← Nat.mul_assoc, hprod]
  rw [← hplist]
  apply korselt_sufficient [p1, p2, p3]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp3
  · exact nodup_three h12 h23
  · simp
  · intro p hp
    rw [hplist]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨k1, hk1.symm⟩
    · exact ⟨k2, hk2.symm⟩
    · exact ⟨k3, hk3.symm⟩

/-! ### 2. Exact `↔` Characterization of `IsStrongPSP` when `v_2(n - 1) = 1` -/

theorem isStrongPSP_iff_of_v2_eq_one {n d0 a : Nat}
    (hn3 : n ≥ 3) (hodd : d0 % 2 = 1) (hn1 : n - 1 = 2 * d0) :
    IsStrongPSP n a ↔ (a ^ d0 % n = 1 ∨ a ^ d0 % n = n - 1) := by
  have hn_odd : n % 2 = 1 := by omega
  constructor
  · rintro ⟨_, _, s, d, hs1, hd_odd, hdecomp, hcond⟩
    have hs_eq_1 : s = 1 := by
      by_cases hs : s = 1
      · exact hs
      · exfalso
        have hs2 : s = (s - 2) + 2 := by omega
        rw [hs2, Nat.pow_succ, Nat.pow_succ] at hdecomp
        have heq : 2 * d0 = 2 * (2 * (2 ^ (s - 2) * d)) := by
          rw [← hn1, hdecomp]
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        have hd0_even : d0 = 2 * (2 ^ (s - 2) * d) := by omega
        omega
    subst hs_eq_1
    simp only [Nat.pow_one] at hdecomp
    have hd_eq : d = d0 := by omega
    subst hd_eq
    rcases hcond with h1 | ⟨r, hr, h2⟩
    · exact Or.inl h1
    · have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.pow_zero, Nat.one_mul] at h2
      exact Or.inr h2
  · intro h
    refine ⟨hn3, hn_odd, 1, d0, by omega, hodd, by simpa using hn1, ?_⟩
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨0, by omega, by simpa using h2⟩

/-! ### 3. Euler Square-Root Witnesses mod `p ≡ 3 (mod 4)` -/

theorem pow_mod_eq_of_mod_eq {x y p : Nat} (h : x % p = y % p) :
    ∀ k : Nat, x ^ k % p = y ^ k % p
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, pow_mod_eq_of_mod_eq h k, h, ← Nat.mul_mod]

private theorem sub_sq_mod_eq {p a : Nat} (hle : a ≤ p) :
    ((p - a) * (p - a)) % p = (a * a) % p := by
  rcases Nat.le.dest hle with ⟨c, rfl⟩
  have hsub : a + c - a = c := by omega
  rw [hsub]
  have hid : c * c + 2 * a * (a + c) = a * a + (a + c) * (a + c) := by
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_comm c a]
    omega
  have hmod1 : (c * c + (2 * a) * (a + c)) % (a + c) = (c * c) % (a + c) :=
    Nat.add_mul_mod_self_right (c * c) (2 * a) (a + c)
  have hmod2 : (a * a + (a + c) * (a + c)) % (a + c) = (a * a) % (a + c) :=
    Nat.add_mul_mod_self_right (a * a) (a + c) (a + c)
  rw [← hmod1, hid, hmod2]

private theorem odd_pow_sub_add_mod_zero {p a : Nat} (hle : a ≤ p) :
    ∀ k : Nat, ((p - a) ^ (2 * k + 1) + a ^ (2 * k + 1)) % p = 0
  | 0 => by
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one]
    rw [show p - a + a = p by omega, Nat.mod_self]
  | k + 1 => by
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, Nat.pow_add (p - a) (2 * k + 1) 2, Nat.pow_add a (2 * k + 1) 2]
    have hsq1 : (p - a) ^ 2 = (p - a) * (p - a) := by rw [Nat.pow_succ, Nat.pow_one]
    have hsq2 : a ^ 2 = a * a := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hsq1, hsq2]
    have ht1 : ((p - a) ^ (2 * k + 1) * ((p - a) * (p - a))) % p =
               ((p - a) ^ (2 * k + 1) * (a * a)) % p := by
      rw [Nat.mul_mod, sub_sq_mod_eq hle, ← Nat.mul_mod]
    rw [Nat.add_mod, ht1, ← Nat.add_mod, ← Nat.add_mul, Nat.mul_mod,
        odd_pow_sub_add_mod_zero hle k, Nat.zero_mul, Nat.zero_mod]

private theorem coprime_of_lt_prime {a p : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (halt : a < p) :
    Nat.Coprime a p := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · rw [Nat.gcd_comm] at h1; exact h1
  · exfalso
    have hpa : p ∣ a := h2 ▸ Nat.gcd_dvd_right p a
    have hle := Nat.le_of_dvd (by omega) hpa
    omega

/-- Positive quadratic-residue witness: if `(r * r) % p = a` with `1 ≤ a < p`, `p - 1 = 2 * h`,
    and `d = (p - 1) * m + h`, then `a^d % p = 1`. -/
theorem euler_pos_mod_prime {p h m d a r : Nat}
    (hp : IsPrime p) (ha1 : 1 ≤ a) (halt : a < p)
    (hp1 : p - 1 = 2 * h) (hd : d = (p - 1) * m + h)
    (hr : (r * r) % p = a) :
    a ^ d % p = 1 := by
  have hcop_ap : Nat.Coprime a p := coprime_of_lt_prime hp ha1 halt
  have hd_red : a ^ d % p = a ^ h % p := by
    rw [hd, Nat.pow_add, Nat.mul_mod, pow_mul_pred_mod_prime hp hcop_ap, Nat.one_mul, Nat.mod_mod]
  rw [hd_red]
  have hrm_ne0 : r % p ≠ 0 := by
    intro h0
    have : (r * r) % p = 0 := by rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
    omega
  have hcop_rp : Nat.Coprime r p := by
    have hcop_rm : Nat.Coprime (r % p) p :=
      coprime_of_lt_prime hp (by omega) (Nat.mod_lt r (by have := hp.1; omega))
    unfold Nat.Coprime at hcop_rm ⊢
    calc Nat.gcd r p
      _ = Nat.gcd p r := Nat.gcd_comm r p
      _ = Nat.gcd (r % p) p := Nat.gcd_rec p r
      _ = 1 := hcop_rm
  have hrr_mod : (r * r) % p = a % p := by rw [hr, Nat.mod_eq_of_lt halt]
  have hpow_eq : a ^ h % p = (r * r) ^ h % p := (pow_mod_eq_of_mod_eq hrr_mod h).symm
  have hr2 : (r * r) ^ h = r ^ (p - 1) := by
    have hsq : r * r = r ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hsq, ← Nat.pow_mul, ← hp1]
  rw [hpow_eq, hr2]
  exact fermat_little_coprime hp hcop_rp

/-- Negative quadratic-nonresidue witness: if `(r * r) % p = p - a` with `1 ≤ a < p`,
    `p - 1 = 2 * h` with `h` odd, and `d = (p - 1) * m + h`, then `a^d % p = p - 1`. -/
theorem euler_neg_mod_prime {p h m d a r : Nat}
    (hp : IsPrime p) (ha1 : 1 ≤ a) (halt : a < p)
    (hp1 : p - 1 = 2 * h) (hh_odd : h % 2 = 1) (hd : d = (p - 1) * m + h)
    (hr : (r * r) % p = p - a) :
    a ^ d % p = p - 1 := by
  have hcop_ap : Nat.Coprime a p := coprime_of_lt_prime hp ha1 halt
  have hd_red : a ^ d % p = a ^ h % p := by
    rw [hd, Nat.pow_add, Nat.mul_mod, pow_mul_pred_mod_prime hp hcop_ap, Nat.one_mul, Nat.mod_mod]
  rw [hd_red]
  have hpa_pos : (p - a) ^ h % p = 1 :=
    euler_pos_mod_prime (m := 0) (d := h) hp (by omega) (by omega) hp1 (by simp) hr
  have hh_eq : h = 2 * (h / 2) + 1 := by omega
  have hsum0 : ((p - a) ^ h + a ^ h) % p = 0 := by
    rw [hh_eq]
    exact odd_pow_sub_add_mod_zero (by omega) (h / 2)
  have hsum1 : (1 + a ^ h % p) % p = 0 := by
    rw [Nat.add_mod, hpa_pos] at hsum0
    exact hsum0
  have hlt : a ^ h % p < p := Nat.mod_lt _ (by have := hp.1; omega)
  rcases Nat.dvd_of_mod_eq_zero hsum1 with ⟨k, hk⟩
  have hk1 : k = 1 := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hk
    · by_cases hk2 : k ≥ 2
      · exfalso
        have : p * k ≥ p * 2 := Nat.mul_le_mul_left p hk2
        omega
      · omega
  subst hk1
  omega

/-! ### 4. CRT 3-Prime Gluing & Batch Euler Verifier -/

theorem crt_three_primes_pos {p1 p2 p3 n x : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3)
    (h12 : p1 < p2) (h23 : p2 < p3) (hprod : p1 * p2 * p3 = n)
    (hx1 : x % p1 = 1) (hx2 : x % p2 = 1) (hx3 : x % p3 = 1) :
    x % n = 1 := by
  have hx_ge1 : x ≥ 1 := by
    by_cases hx0 : x = 0
    · subst hx0; simp at hx1
    · omega
  have hplist : prodList [p1, p2, p3] = n := by
    simp only [prodList, Nat.mul_one]; rw [← Nat.mul_assoc, hprod]
  have hdvd : prodList [p1, p2, p3] ∣ (x - 1) := by
    apply prodList_dvd_of_forall_dvd
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hp1
      · exact hp2
      · exact hp3
    · exact nodup_three h12 h23
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hx1, Nat.mod_eq_of_lt hp1.1]))
      · exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hx2, Nat.mod_eq_of_lt hp2.1]))
      · exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hx3, Nat.mod_eq_of_lt hp3.1]))
  rw [hplist] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hn_ge2 : n ≥ 2 := by
    calc 2 ≤ p1 := hp1.1
      _ = p1 * 1 * 1 := by simp
      _ ≤ p1 * p2 * p3 := Nat.mul_le_mul (Nat.mul_le_mul_left p1 (by have := hp2.1; omega)) (by have := hp3.1; omega)
      _ = n := hprod
  have heq : x = 1 + n * k := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn_ge2]

theorem crt_three_primes_neg {p1 p2 p3 n x : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3)
    (h12 : p1 < p2) (h23 : p2 < p3) (hprod : p1 * p2 * p3 = n)
    (hx1 : x % p1 = p1 - 1) (hx2 : x % p2 = p2 - 1) (hx3 : x % p3 = p3 - 1) :
    x % n = n - 1 := by
  have hplist : prodList [p1, p2, p3] = n := by
    simp only [prodList, Nat.mul_one]; rw [← Nat.mul_assoc, hprod]
  have hdvd : prodList [p1, p2, p3] ∣ (x + 1) := by
    apply prodList_dvd_of_forall_dvd
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hp1
      · exact hp2
      · exact hp3
    · exact nodup_three h12 h23
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hx1, Nat.mod_eq_of_lt hp1.1, show p - 1 + 1 = p by have := hp1.1; omega, Nat.mod_self]
      · apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hx2, Nat.mod_eq_of_lt hp2.1, show p - 1 + 1 = p by have := hp2.1; omega, Nat.mod_self]
      · apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hx3, Nat.mod_eq_of_lt hp3.1, show p - 1 + 1 = p by have := hp3.1; omega, Nat.mod_self]
  rw [hplist] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hk_ge1 : k ≥ 1 := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hk
    · omega
  have hn_ge2 : n ≥ 2 := by
    calc 2 ≤ p1 := hp1.1
      _ = p1 * 1 * 1 := by simp
      _ ≤ p1 * p2 * p3 := Nat.mul_le_mul (Nat.mul_le_mul_left p1 (by have := hp2.1; omega)) (by have := hp3.1; omega)
      _ = n := hprod
  have heq : x = (n - 1) + n * (k - 1) := by
    have hmul : n * k = n * (k - 1) + n := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

structure EulerTripleWitness where
  q   : Nat
  pos : Bool
  r1  : Nat
  r2  : Nat
  r3  : Nat

def checkOneEuler (p1 p2 p3 : Nat) (w : EulerTripleWitness) : Bool :=
  Bool.and (Nat.ble 2 w.q)
  (Bool.and (Nat.ble w.q 3580)
  (Bool.and (checkNoDiv2D w.q 60 1 2)
  (Bool.and (Nat.ble (Nat.add w.q 1) p1)
  (Bool.and (Nat.ble (Nat.add w.q 1) p2)
  (Bool.and (Nat.ble (Nat.add w.q 1) p3)
    (cond w.pos
      (Bool.and (Nat.beq (Nat.mod (Nat.mul w.r1 w.r1) p1) w.q)
      (Bool.and (Nat.beq (Nat.mod (Nat.mul w.r2 w.r2) p2) w.q)
                (Nat.beq (Nat.mod (Nat.mul w.r3 w.r3) p3) w.q)))
      (Bool.and (Nat.beq (Nat.mod (Nat.mul w.r1 w.r1) p1) (Nat.sub p1 w.q))
      (Bool.and (Nat.beq (Nat.mod (Nat.mul w.r2 w.r2) p2) (Nat.sub p2 w.q))
                (Nat.beq (Nat.mod (Nat.mul w.r3 w.r3) p3) (Nat.sub p3 w.q))))))))))

def checkEulerBatch (p1 p2 p3 : Nat) : List EulerTripleWitness → Bool
  | [] => true
  | w :: ws => Bool.and (checkOneEuler p1 p2 p3 w) (checkEulerBatch p1 p2 p3 ws)

/-- Structural metadata tying `n = p1 * p2 * p3` to `d = (n - 1)/2` and `h_i = (p_i - 1)/2`. -/
structure StrongCarmichaelParams (p1 p2 p3 n d h1 h2 h3 m1 m2 m3 : Nat) : Prop where
  hp1   : IsPrime p1
  hp2   : IsPrime p2
  hp3   : IsPrime p3
  h12   : p1 < p2
  h23   : p2 < p3
  hn3   : n ≥ 3
  hprod : p1 * p2 * p3 = n
  hn1   : n - 1 = 2 * d
  hdodd : d % 2 = 1
  hp1h  : p1 - 1 = 2 * h1
  hp2h  : p2 - 1 = 2 * h2
  hp3h  : p3 - 1 = 2 * h3
  hh1   : h1 % 2 = 1
  hh2   : h2 % 2 = 1
  hh3   : h3 % 2 = 1
  hd1   : d = (p1 - 1) * m1 + h1
  hd2   : d = (p2 - 1) * m2 + h2
  hd3   : d = (p3 - 1) * m3 + h3

theorem strongPSP_of_checkOneEuler
    {p1 p2 p3 n d h1 h2 h3 m1 m2 m3 : Nat}
    (P : StrongCarmichaelParams p1 p2 p3 n d h1 h2 h3 m1 m2 m3)
    {w : EulerTripleWitness}
    (hw : checkOneEuler p1 p2 p3 w = true) :
    IsPrime w.q ∧ IsStrongPSP n w.q := by
  unfold checkOneEuler at hw
  simp only [Bool.and_eq_true, Nat.ble_eq] at hw
  rcases hw with ⟨hq2, hqmax, hnodiv, hqp1, hqp2, hqp3, hsign⟩
  change w.q + 1 ≤ p1 at hqp1
  change w.q + 1 ≤ p2 at hqp2
  change w.q + 1 ≤ p3 at hqp3
  have hq_prime : IsPrime w.q :=
    prime_of_checkNoDiv2D hq2 hnodiv (by omega)
  refine ⟨hq_prime, (isStrongPSP_iff_of_v2_eq_one P.hn3 P.hdodd P.hn1).mpr ?_⟩
  cases hpos : w.pos
  · rw [hpos] at hsign
    simp only [cond, Bool.and_eq_true, Nat.beq_eq] at hsign
    rcases hsign with ⟨hr1, hr2, hr3⟩
    change (w.r1 * w.r1) % p1 = p1 - w.q at hr1
    change (w.r2 * w.r2) % p2 = p2 - w.q at hr2
    change (w.r3 * w.r3) % p3 = p3 - w.q at hr3
    have hm1 : w.q ^ d % p1 = p1 - 1 :=
      euler_neg_mod_prime P.hp1 (by omega) (by omega) P.hp1h P.hh1 P.hd1 hr1
    have hm2 : w.q ^ d % p2 = p2 - 1 :=
      euler_neg_mod_prime P.hp2 (by omega) (by omega) P.hp2h P.hh2 P.hd2 hr2
    have hm3 : w.q ^ d % p3 = p3 - 1 :=
      euler_neg_mod_prime P.hp3 (by omega) (by omega) P.hp3h P.hh3 P.hd3 hr3
    exact Or.inr (crt_three_primes_neg P.hp1 P.hp2 P.hp3 P.h12 P.h23 P.hprod hm1 hm2 hm3)
  · rw [hpos] at hsign
    simp only [cond, Bool.and_eq_true, Nat.beq_eq] at hsign
    rcases hsign with ⟨hr1, hr2, hr3⟩
    change (w.r1 * w.r1) % p1 = w.q at hr1
    change (w.r2 * w.r2) % p2 = w.q at hr2
    change (w.r3 * w.r3) % p3 = w.q at hr3
    have hm1 : w.q ^ d % p1 = 1 :=
      euler_pos_mod_prime P.hp1 (by omega) (by omega) P.hp1h P.hd1 hr1
    have hm2 : w.q ^ d % p2 = 1 :=
      euler_pos_mod_prime P.hp2 (by omega) (by omega) P.hp2h P.hd2 hr2
    have hm3 : w.q ^ d % p3 = 1 :=
      euler_pos_mod_prime P.hp3 (by omega) (by omega) P.hp3h P.hd3 hr3
    exact Or.inl (crt_three_primes_pos P.hp1 P.hp2 P.hp3 P.h12 P.h23 P.hprod hm1 hm2 hm3)

theorem strongPSP_of_checkEulerBatch
    {p1 p2 p3 n d h1 h2 h3 m1 m2 m3 : Nat}
    (P : StrongCarmichaelParams p1 p2 p3 n d h1 h2 h3 m1 m2 m3)
    {ws : List EulerTripleWitness}
    (hbatch : checkEulerBatch p1 p2 p3 ws = true) :
    ∀ q ∈ ws.map (·.q), IsPrime q ∧ IsStrongPSP n q := by
  induction ws with
  | nil => intro q hq; simp at hq
  | cons w rest ih =>
    unfold checkEulerBatch at hbatch
    simp only [Bool.and_eq_true] at hbatch
    intro q hq
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact strongPSP_of_checkOneEuler P hbatch.1
    · exact ih hbatch.2 q hmem

/-! ### 5. Mixed-Sign Non-Strong-PSP Theorem (`¬ IsStrongPSP n 3581`) -/

theorem not_strongPSP_of_disagree {n d a pi pj : Nat}
    (hn3 : n ≥ 3) (hdodd : d % 2 = 1) (hn1 : n - 1 = 2 * d)
    (hpi3 : pi ≥ 3) (hpj3 : pj ≥ 3)
    (hpi_dvd : pi ∣ n) (hpj_dvd : pj ∣ n)
    (hpos : a ^ d % pi = 1) (hneg : a ^ d % pj = pj - 1) :
    ¬ IsStrongPSP n a := by
  rw [isStrongPSP_iff_of_v2_eq_one hn3 hdodd hn1]
  rintro (hone | hsub)
  · have hpj_one : a ^ d % pj = 1 := pow_mod_dvd hpj_dvd hone (by omega)
    omega
  · have hdiv : a ^ d = n * (a ^ d / n) + a ^ d % n := (Nat.div_add_mod (a ^ d) n).symm
    rw [hsub] at hdiv
    have hndvd : n ∣ (a ^ d + 1) := ⟨a ^ d / n + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
    have hpidvd : pi ∣ (a ^ d + 1) := Nat.dvd_trans hpi_dvd hndvd
    have hmod0 : (a ^ d + 1) % pi = 0 := Nat.mod_eq_zero_of_dvd hpidvd
    rw [Nat.add_mod, hpos, show (1 + 1 % pi) = 2 by rw [Nat.mod_eq_of_lt (by omega)],
        Nat.mod_eq_of_lt (by omega)] at hmod0
    omega

/-! ### 6. Multiplicativity Lifting & Gap-Free Prime Completeness on `[2..3580]` -/

private theorem pred_sq_mod_eq_one {n : Nat} (hn : n ≥ 3) :
    ((n - 1) * (n - 1)) % n = 1 := by
  have h1le : 1 ≤ n := by omega
  have hmod : ((n - 1) * (n - 1)) % n = (1 * 1) % n := sub_sq_mod_eq h1le
  rw [hmod, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]

theorem strongPSP_mul_of_v2_eq_one {n d a b : Nat}
    (hn3 : n ≥ 3) (hdodd : d % 2 = 1) (hn1 : n - 1 = 2 * d)
    (ha : IsStrongPSP n a) (hb : IsStrongPSP n b) :
    IsStrongPSP n (a * b) := by
  rw [isStrongPSP_iff_of_v2_eq_one hn3 hdodd hn1] at ha hb ⊢
  rw [Nat.mul_pow, Nat.mul_mod]
  rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
  · rw [ha1, hb1, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]; exact Or.inl rfl
  · rw [ha1, hb2, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]; exact Or.inr rfl
  · rw [ha2, hb1, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]; exact Or.inr rfl
  · rw [ha2, hb2, pred_sq_mod_eq_one hn3]; exact Or.inl rfl

def findSmallDiv (a : Nat) : Nat → Nat → Nat
  | 0, _ => a
  | f + 1, k => if Nat.beq (Nat.mod a k) 0 then k else findSmallDiv a f (k + 1)

def listHas (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Bool.or (Nat.beq x y) (listHas x ys)

private theorem mem_of_listHas {x : Nat} {xs : List Nat} (h : listHas x xs = true) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    unfold listHas at h
    simp only [Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih hrest)

def checkOneBaseCover (primes : List Nat) (a : Nat) : Bool :=
  Bool.or (listHas a primes)
    (let p := findSmallDiv a 60 2
     let q := Nat.div a p
     Bool.and (Nat.ble 2 p)
     (Bool.and (Nat.ble (Nat.add p 1) a)
     (Bool.and (Nat.ble 2 q)
     (Bool.and (Nat.ble (Nat.add q 1) a)
               (Nat.beq (Nat.mul p q) a)))))

def checkBasesCover (primes : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | cnt + 1, cur =>
    Bool.and (checkOneBaseCover primes cur) (checkBasesCover primes cnt (cur + 1))

private theorem checkOneBaseCover_of_range {primes : List Nat} {cnt cur a : Nat}
    (h : checkBasesCover primes cnt cur = true)
    (hlo : cur ≤ a) (hhi : a < cur + cnt) :
    checkOneBaseCover primes a = true := by
  induction cnt generalizing cur with
  | zero => omega
  | succ c ih =>
    unfold checkBasesCover at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : a = cur
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

/-- Lifts `IsStrongPSP n q` from `q ∈ primes` to **every integer** `2 ≤ a < 2 + cnt`! -/
theorem all_bases_strongPSP_of_cover {n d cnt : Nat} {primes : List Nat}
    (hn3 : n ≥ 3) (hdodd : d % 2 = 1) (hn1 : n - 1 = 2 * d)
    (hprimes : ∀ q ∈ primes, IsStrongPSP n q)
    (hcover : checkBasesCover primes cnt 2 = true) :
    ∀ a : Nat, 2 ≤ a → a < 2 + cnt → IsStrongPSP n a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro hlo hhi
    have hone : checkOneBaseCover primes a = true :=
      checkOneBaseCover_of_range hcover hlo hhi
    unfold checkOneBaseCover at hone
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hone
    rcases hone with hmem | ⟨hp2, hplt, hq2, hqlt, hpq⟩
    · exact hprimes a (mem_of_listHas hmem)
    · let p := findSmallDiv a 60 2
      let q := a / p
      change 2 ≤ p at hp2
      change p + 1 ≤ a at hplt
      change 2 ≤ q at hq2
      change q + 1 ≤ a at hqlt
      change p * q = a at hpq
      have hsp_p : IsStrongPSP n p := ih p (by omega) hp2 (by omega)
      have hsp_q : IsStrongPSP n q := ih q (by omega) hq2 (by omega)
      rw [← hpq]
      exact strongPSP_mul_of_v2_eq_one hn3 hdodd hn1 hsp_p hsp_q

/-- Proves that `primes` contains **every** prime `< 2 + cnt` (zero gaps/omissions!). -/
theorem all_primes_lt_in_list_of_cover {cnt : Nat} {primes : List Nat}
    (hcover : checkBasesCover primes cnt 2 = true) :
    ∀ p : Nat, IsPrime p → p < 2 + cnt → p ∈ primes := by
  intro p hp hhi
  have hlo : 2 ≤ p := hp.1
  have hone : checkOneBaseCover primes p = true :=
    checkOneBaseCover_of_range hcover hlo hhi
  unfold checkOneBaseCover at hone
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hone
  rcases hone with hmem | ⟨hd2, hdlt, _, _, hdq⟩
  · exact mem_of_listHas hmem
  · exfalso
    let d := findSmallDiv p 60 2
    let q := p / d
    change 2 ≤ d at hd2
    change d + 1 ≤ p at hdlt
    change d * q = p at hdq
    have hdvd : d ∣ p := ⟨q, hdq.symm⟩
    rcases hp.2 d hdvd with h1 | h2 <;> omega

end SPSP500Verify
