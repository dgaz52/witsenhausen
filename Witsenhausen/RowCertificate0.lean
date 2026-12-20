module
public import Witsenhausen.PolynomialCheck
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem checked0 : IntegerMix.checkPart 0 (IntegerMix.goal 0) = true := by
  rw [rowCheck_eq 0 (by decide)]
  decide +kernel

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
