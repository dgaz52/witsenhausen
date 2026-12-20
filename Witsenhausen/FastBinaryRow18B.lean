module
public import Witsenhausen.FastBinaryRow18A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice18_200 : slice 18 word18A 200 80 = true := by decide +kernel
theorem slice18_280 : slice 18 word18A 280 60 = true := by decide +kernel
theorem slice18_340 : slice 18 word18A 340 60 = true := by decide +kernel
theorem slice18_400 : slice 18 word18A 400 32 = true := by decide +kernel
theorem slice18_432 : slice 18 word18A 432 32 = true := by decide +kernel
theorem slice18_464 : slice 18 word18A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
