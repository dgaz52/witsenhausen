module
public import Witsenhausen.FastBinaryRow5A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice5_200 : slice 5 word5A 200 80 = true := by decide +kernel
theorem slice5_280 : slice 5 word5A 280 60 = true := by decide +kernel
theorem slice5_340 : slice 5 word5A 340 60 = true := by decide +kernel
theorem slice5_400 : slice 5 word5A 400 32 = true := by decide +kernel
theorem slice5_432 : slice 5 word5A 432 32 = true := by decide +kernel
theorem slice5_464 : slice 5 word5A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
