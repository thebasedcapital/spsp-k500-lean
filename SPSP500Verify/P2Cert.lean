/- Full 97-step ECPP certificate assembly for p2Val (5076 bits). -/
import SPSP500Verify.Core
import SPSP500Verify.RecordConstants
import SPSP500Verify.Steps.P2_Part_01
import SPSP500Verify.Steps.P2_Part_02
import SPSP500Verify.Steps.P2_Part_03
import SPSP500Verify.Steps.P2_Part_04
import SPSP500Verify.Steps.P2_Part_05
import SPSP500Verify.Steps.P2_Part_06
import SPSP500Verify.Steps.P2_Part_07
import SPSP500Verify.Steps.P2_Part_08
import SPSP500Verify.Steps.P2_Part_09
import SPSP500Verify.Steps.P2_Part_10
import SPSP500Verify.Steps.P2_Part_11
import SPSP500Verify.Steps.P2_Part_12

namespace SPSP500Verify

theorem p2_verified_steps : VerifiedECPPSteps p2Val p2BasePrime :=
  verifiedECPPSteps_trans p2_part_01 (
  verifiedECPPSteps_trans p2_part_02 (
  verifiedECPPSteps_trans p2_part_03 (
  verifiedECPPSteps_trans p2_part_04 (
  verifiedECPPSteps_trans p2_part_05 (
  verifiedECPPSteps_trans p2_part_06 (
  verifiedECPPSteps_trans p2_part_07 (
  verifiedECPPSteps_trans p2_part_08 (
  verifiedECPPSteps_trans p2_part_09 (
  verifiedECPPSteps_trans p2_part_10 (
  verifiedECPPSteps_trans p2_part_11 (
  p2_part_12)))))))))))

theorem p2_prime (hhw : HasseWeilReduction) : IsPrime p2Val :=
  prime_of_verifiedECPPSteps hhw p2_verified_steps prime_base_p2

end SPSP500Verify
