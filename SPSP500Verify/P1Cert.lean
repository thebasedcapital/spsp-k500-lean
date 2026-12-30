/- Full 88-step ECPP certificate assembly for p1Val (5074 bits). -/
import SPSP500Verify.Core
import SPSP500Verify.RecordConstants
import SPSP500Verify.Steps.P1_Part_01
import SPSP500Verify.Steps.P1_Part_02
import SPSP500Verify.Steps.P1_Part_03
import SPSP500Verify.Steps.P1_Part_04
import SPSP500Verify.Steps.P1_Part_05
import SPSP500Verify.Steps.P1_Part_06
import SPSP500Verify.Steps.P1_Part_07
import SPSP500Verify.Steps.P1_Part_08
import SPSP500Verify.Steps.P1_Part_09
import SPSP500Verify.Steps.P1_Part_10
import SPSP500Verify.Steps.P1_Part_11
import SPSP500Verify.Steps.P1_Part_12

namespace SPSP500Verify

theorem p1_verified_steps : VerifiedECPPSteps p1Val p1BasePrime :=
  verifiedECPPSteps_trans p1_part_01 (
  verifiedECPPSteps_trans p1_part_02 (
  verifiedECPPSteps_trans p1_part_03 (
  verifiedECPPSteps_trans p1_part_04 (
  verifiedECPPSteps_trans p1_part_05 (
  verifiedECPPSteps_trans p1_part_06 (
  verifiedECPPSteps_trans p1_part_07 (
  verifiedECPPSteps_trans p1_part_08 (
  verifiedECPPSteps_trans p1_part_09 (
  verifiedECPPSteps_trans p1_part_10 (
  verifiedECPPSteps_trans p1_part_11 (
  p1_part_12)))))))))))

theorem p1_prime (hhw : HasseWeilReduction) : IsPrime p1Val :=
  prime_of_verifiedECPPSteps hhw p1_verified_steps prime_base_p1

end SPSP500Verify
