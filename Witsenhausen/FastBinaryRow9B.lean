module
public import Witsenhausen.FastBinaryRow9A
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice9_200 : slice 9 word9A 200 80 = true := by decide +kernel
theorem slice9_280 : slice 9 word9A 280 60 = true := by decide +kernel
theorem slice9_340 : slice 9 word9A 340 60 = true := by decide +kernel
theorem slice9_400 : slice 9 word9A 400 32 = true := by decide +kernel
theorem slice9_432 : slice 9 word9A 432 32 = true := by decide +kernel
theorem slice9_464 : slice 9 word9A 464 40 = true := by decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
