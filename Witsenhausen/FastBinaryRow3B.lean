module
public import Witsenhausen.FastBinaryRow3A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice3_200 : slice 3 word3A 200 80 = true := by decide +kernel
theorem slice3_280 : slice 3 word3A 280 60 = true := by decide +kernel
theorem slice3_340 : slice 3 word3A 340 60 = true := by decide +kernel
theorem slice3_400 : slice 3 word3A 400 32 = true := by decide +kernel
theorem slice3_432 : slice 3 word3A 432 32 = true := by decide +kernel
theorem slice3_464 : slice 3 word3A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
