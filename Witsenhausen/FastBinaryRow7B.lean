module
public import Witsenhausen.FastBinaryRow7A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice7_200 : slice 7 word7A 200 80 = true := by decide +kernel
theorem slice7_280 : slice 7 word7A 280 60 = true := by decide +kernel
theorem slice7_340 : slice 7 word7A 340 60 = true := by decide +kernel
theorem slice7_400 : slice 7 word7A 400 32 = true := by decide +kernel
theorem slice7_432 : slice 7 word7A 432 32 = true := by decide +kernel
theorem slice7_464 : slice 7 word7A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
