module
public import Witsenhausen.FastBinaryRow12A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice12_200 : slice 12 word12A 200 80 = true := by decide +kernel
theorem slice12_280 : slice 12 word12A 280 60 = true := by decide +kernel
theorem slice12_340 : slice 12 word12A 340 60 = true := by decide +kernel
theorem slice12_400 : slice 12 word12A 400 32 = true := by decide +kernel
theorem slice12_432 : slice 12 word12A 432 32 = true := by decide +kernel
theorem slice12_464 : slice 12 word12A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
