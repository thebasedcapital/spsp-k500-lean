/- Full 90-step ECPP certificate assembly for p3Val (5078 bits). -/
import SPSP500Verify.Core
import SPSP500Verify.RecordConstants
import SPSP500Verify.Steps.P3_Part_01
import SPSP500Verify.Steps.P3_Part_02
import SPSP500Verify.Steps.P3_Part_03
import SPSP500Verify.Steps.P3_Part_04
import SPSP500Verify.Steps.P3_Part_05
import SPSP500Verify.Steps.P3_Part_06
import SPSP500Verify.Steps.P3_Part_07
import SPSP500Verify.Steps.P3_Part_08
import SPSP500Verify.Steps.P3_Part_09
import SPSP500Verify.Steps.P3_Part_10
import SPSP500Verify.Steps.P3_Part_11
import SPSP500Verify.Steps.P3_Part_12

namespace SPSP500Verify

theorem p3_verified_steps : VerifiedECPPSteps p3Val p3BasePrime :=
  verifiedECPPSteps_trans p3_part_01 (
  verifiedECPPSteps_trans p3_part_02 (
  verifiedECPPSteps_trans p3_part_03 (
  verifiedECPPSteps_trans p3_part_04 (
  verifiedECPPSteps_trans p3_part_05 (
  verifiedECPPSteps_trans p3_part_06 (
  verifiedECPPSteps_trans p3_part_07 (
  verifiedECPPSteps_trans p3_part_08 (
  verifiedECPPSteps_trans p3_part_09 (
  verifiedECPPSteps_trans p3_part_10 (
  verifiedECPPSteps_trans p3_part_11 (
  p3_part_12)))))))))))

theorem p3_prime (hhw : HasseWeilReduction) : IsPrime p3Val :=
  prime_of_verifiedECPPSteps hhw p3_verified_steps prime_base_p3

end SPSP500Verify
