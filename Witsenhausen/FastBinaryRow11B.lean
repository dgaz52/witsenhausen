module
public import Witsenhausen.FastBinaryRow11A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice11_200 : slice 11 word11A 200 80 = true := by decide +kernel
theorem slice11_280 : slice 11 word11A 280 60 = true := by decide +kernel
theorem slice11_340 : slice 11 word11A 340 60 = true := by decide +kernel
theorem slice11_400 : slice 11 word11A 400 32 = true := by decide +kernel
theorem slice11_432 : slice 11 word11A 432 32 = true := by decide +kernel
theorem slice11_464 : slice 11 word11A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
