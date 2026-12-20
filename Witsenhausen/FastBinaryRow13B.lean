module
public import Witsenhausen.FastBinaryRow13A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice13_200 : slice 13 word13A 200 80 = true := by decide +kernel
theorem slice13_280 : slice 13 word13A 280 60 = true := by decide +kernel
theorem slice13_340 : slice 13 word13A 340 60 = true := by decide +kernel
theorem slice13_400 : slice 13 word13A 400 32 = true := by decide +kernel
theorem slice13_432 : slice 13 word13A 432 32 = true := by decide +kernel
theorem slice13_464 : slice 13 word13A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
