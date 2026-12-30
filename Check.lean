/-
  Check.lean: Standalone kernel axiom audit for all main K=500 Strong Carmichael theorems.
  Verifies zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

import SPSP500Verify
import Solution

#print axioms SPSP500Verify.goldwasser_kilian_prime
#print axioms SPSP500Verify.ecpp_chain_sound
#print axioms SPSP500Verify.checkECPPStepFast_props
#print axioms SPSP500Verify.prime_of_verifiedECPPSteps
#print axioms SPSP500Verify.pocklington_modPow64
#print axioms SPSP500Verify.prime_base_p1
#print axioms SPSP500Verify.prime_base_p2
#print axioms SPSP500Verify.prime_base_p3
#print axioms SPSP500Verify.korselt_sufficient
#print axioms SPSP500Verify.isStrongPSP_iff_of_v2_eq_one
#print axioms SPSP500Verify.p1_verified_steps
#print axioms SPSP500Verify.p2_verified_steps
#print axioms SPSP500Verify.p3_verified_steps
#print axioms SPSP500Verify.p1_prime
#print axioms SPSP500Verify.p2_prime
#print axioms SPSP500Verify.p3_prime
#print axioms SPSP500Verify.record_factorization
#print axioms SPSP500Verify.record_is_carmichael
#print axioms SPSP500Verify.first500Primes_exact
#print axioms SPSP500Verify.record_strong_psp_500_primes
#print axioms SPSP500Verify.record_strong_psp_all_3579_bases
#print axioms SPSP500Verify.record_fails_at_3581
#print axioms SPSP500Challenge.record_carmichael_solution
#print axioms SPSP500Challenge.record_strong_psp_all_3579_bases_solution
#print axioms SPSP500Challenge.record_exact_minimality_3581_solution
