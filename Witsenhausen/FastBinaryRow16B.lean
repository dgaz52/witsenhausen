module
public import Witsenhausen.FastBinaryRow16A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice16_200 : slice 16 word16A 200 80 = true := by decide +kernel
theorem slice16_280 : slice 16 word16A 280 60 = true := by decide +kernel
theorem slice16_340 : slice 16 word16A 340 60 = true := by decide +kernel
theorem slice16_400 : slice 16 word16A 400 32 = true := by decide +kernel
theorem slice16_432 : slice 16 word16A 432 32 = true := by decide +kernel
theorem slice16_464 : slice 16 word16A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
