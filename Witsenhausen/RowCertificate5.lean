module
public import Witsenhausen.PolynomialCheck
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem checked5 : IntegerMix.checkPart 5 (IntegerMix.goal 5) = true := by
  rw [rowCheck_eq 5 (by decide)]
  decide +kernel

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Convolution
