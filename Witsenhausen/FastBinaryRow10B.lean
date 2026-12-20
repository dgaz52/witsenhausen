module
public import Witsenhausen.FastBinaryRow10A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice10_200 : slice 10 word10A 200 80 = true := by decide +kernel
theorem slice10_280 : slice 10 word10A 280 60 = true := by decide +kernel
theorem slice10_340 : slice 10 word10A 340 60 = true := by decide +kernel
theorem slice10_400 : slice 10 word10A 400 32 = true := by decide +kernel
theorem slice10_432 : slice 10 word10A 432 32 = true := by decide +kernel
theorem slice10_464 : slice 10 word10A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
