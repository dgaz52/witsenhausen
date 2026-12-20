module
public import Witsenhausen.FastBinaryRow4A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice4_200 : slice 4 word4A 200 80 = true := by decide +kernel
theorem slice4_280 : slice 4 word4A 280 60 = true := by decide +kernel
theorem slice4_340 : slice 4 word4A 340 60 = true := by decide +kernel
theorem slice4_400 : slice 4 word4A 400 32 = true := by decide +kernel
theorem slice4_432 : slice 4 word4A 432 32 = true := by decide +kernel
theorem slice4_464 : slice 4 word4A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
