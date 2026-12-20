module
public import Witsenhausen.FastBinaryRow2A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice2_200 : slice 2 word2A 200 80 = true := by decide +kernel
theorem slice2_280 : slice 2 word2A 280 60 = true := by decide +kernel
theorem slice2_340 : slice 2 word2A 340 60 = true := by decide +kernel
theorem slice2_400 : slice 2 word2A 400 32 = true := by decide +kernel
theorem slice2_432 : slice 2 word2A 432 32 = true := by decide +kernel
theorem slice2_464 : slice 2 word2A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
