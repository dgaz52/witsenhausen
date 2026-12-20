module
public import Witsenhausen.PolynomialCheck
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem checked1 : IntegerMix.checkPart 1 (IntegerMix.goal 1) = true := by
  rw [rowCheck_eq 1 (by decide)]
  decide +kernel

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
