module
public import Witsenhausen.FastBinaryRow17A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice17_200 : slice 17 word17A 200 80 = true := by decide +kernel
theorem slice17_280 : slice 17 word17A 280 60 = true := by decide +kernel
theorem slice17_340 : slice 17 word17A 340 60 = true := by decide +kernel
theorem slice17_400 : slice 17 word17A 400 32 = true := by decide +kernel
theorem slice17_432 : slice 17 word17A 432 32 = true := by decide +kernel
theorem slice17_464 : slice 17 word17A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
