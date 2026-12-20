module
public import Witsenhausen.FastBinaryRow8A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice8_200 : slice 8 word8A 200 80 = true := by decide +kernel
theorem slice8_280 : slice 8 word8A 280 60 = true := by decide +kernel
theorem slice8_340 : slice 8 word8A 340 60 = true := by decide +kernel
theorem slice8_400 : slice 8 word8A 400 32 = true := by decide +kernel
theorem slice8_432 : slice 8 word8A 432 32 = true := by decide +kernel
theorem slice8_464 : slice 8 word8A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
