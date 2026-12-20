module
public import Witsenhausen.FastBinaryRow14A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice14_200 : slice 14 word14A 200 80 = true := by decide +kernel
theorem slice14_280 : slice 14 word14A 280 60 = true := by decide +kernel
theorem slice14_340 : slice 14 word14A 340 60 = true := by decide +kernel
theorem slice14_400 : slice 14 word14A 400 32 = true := by decide +kernel
theorem slice14_432 : slice 14 word14A 432 32 = true := by decide +kernel
theorem slice14_464 : slice 14 word14A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
