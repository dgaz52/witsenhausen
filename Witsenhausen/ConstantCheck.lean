module
public import Witsenhausen.ConstantBranch
public import Witsenhausen.UpperContraction
@[expose] public section
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem constant_check : checkPart 6 52222570 = true := by
  rw [checkPart, kernelNum, combine, scalar_eq]
  decide +kernel

theorem constant_cost : (shortCost 13:ℝ) ≤ 52222570/10^22 :=
  part_le 6 (by decide) _ constant_check

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
