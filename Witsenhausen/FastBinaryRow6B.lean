module
public import Witsenhausen.FastBinaryRow6A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice6_200 : slice 6 word6A 200 80 = true := by decide +kernel
theorem slice6_280 : slice 6 word6A 280 60 = true := by decide +kernel
theorem slice6_340 : slice 6 word6A 340 60 = true := by decide +kernel
theorem slice6_400 : slice 6 word6A 400 32 = true := by decide +kernel
theorem slice6_432 : slice 6 word6A 432 32 = true := by decide +kernel
theorem slice6_464 : slice 6 word6A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
