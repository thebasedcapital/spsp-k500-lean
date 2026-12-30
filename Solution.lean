/-
  Solution.lean: Proves every benchmark statement in `Challenge.lean`.
-/

import Challenge
import SPSP500Verify

namespace SPSP500Challenge

open SPSP500Verify

theorem ecpp_chain_soundness_solution : ECPPChainSoundnessStmt :=
  fun _ h => ecpp_chain_sound h

theorem korselt_sufficiency_solution : KorseltSufficiencyStmt :=
  fun ps hps hnd hlen hk => korselt_sufficient ps hps hnd hlen hk

theorem base_primes_unconditional_solution : BasePrimesUnconditionalStmt :=
  ⟨prime_base_p1, prime_base_p2, prime_base_p3⟩

theorem record_factorization_solution : RecordFactorizationStmt :=
  record_factorization

theorem three_factors_ecpp_prime_solution : ThreeFactorsECPPPrimeStmt :=
  fun hhw => ⟨p1_prime hhw, p2_prime hhw, p3_prime hhw⟩

theorem record_carmichael_solution : RecordCarmichaelStmt :=
  record_is_carmichael

theorem first_500_primes_exact_solution : First500PrimesExactStmt :=
  first500Primes_exact

theorem record_strong_psp_500_primes_solution : RecordStrongPSP500PrimesStmt :=
  record_strong_psp_500_primes

theorem record_strong_psp_all_3579_bases_solution : RecordStrongPSPAll3579BasesStmt :=
  record_strong_psp_all_3579_bases

theorem record_exact_minimality_3581_solution : RecordExactMinimality3581Stmt :=
  record_fails_at_3581

end SPSP500Challenge
