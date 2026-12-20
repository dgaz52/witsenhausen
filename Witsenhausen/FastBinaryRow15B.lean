module
public import Witsenhausen.FastBinaryRow15A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice15_200 : slice 15 word15A 200 80 = true := by decide +kernel
theorem slice15_280 : slice 15 word15A 280 60 = true := by decide +kernel
theorem slice15_340 : slice 15 word15A 340 60 = true := by decide +kernel
theorem slice15_400 : slice 15 word15A 400 32 = true := by decide +kernel
theorem slice15_432 : slice 15 word15A 432 32 = true := by decide +kernel
theorem slice15_464 : slice 15 word15A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
