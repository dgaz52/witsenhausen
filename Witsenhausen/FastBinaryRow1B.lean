module
public import Witsenhausen.FastBinaryRow1A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice1_200 : slice 1 word1A 200 80 = true := by decide +kernel
theorem slice1_280 : slice 1 word1A 280 60 = true := by decide +kernel
theorem slice1_340 : slice 1 word1A 340 60 = true := by decide +kernel
theorem slice1_400 : slice 1 word1A 400 32 = true := by decide +kernel
theorem slice1_432 : slice 1 word1A 432 32 = true := by decide +kernel
theorem slice1_464 : slice 1 word1A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
