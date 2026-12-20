module
public import Witsenhausen.FastBinaryRow14B
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem slice14_504 : slice 14 word14A 504 32 = true := by decide +kernel
theorem slice14_536 : slice 14 word14A 536 32 = true := by decide +kernel
theorem slice14_568 : slice 14 word14A 568 32 = true := by decide +kernel
theorem slice14_600 : slice 14 word14A 600 32 = true := by decide +kernel
theorem slice14_632 : slice 14 word14A 632 19 = true := by decide +kernel

theorem valid14 : ValidWord 14 word14A := by
  intro j hj
  by_cases h24 : j < 24
  · exact slice_spec slice14_0 j (by omega) h24
  by_cases h56 : j < 56
  · exact slice_spec slice14_24 j (by omega) h56
  by_cases h88 : j < 88
  · exact slice_spec slice14_56 j (by omega) h88
  by_cases h128 : j < 128
  · exact slice_spec slice14_88 j (by omega) h128
  by_cases h200 : j < 200
  · exact slice_spec slice14_128 j (by omega) h200
  by_cases h280 : j < 280
  · exact slice_spec slice14_200 j (by omega) h280
  by_cases h340 : j < 340
  · exact slice_spec slice14_280 j (by omega) h340
  by_cases h400 : j < 400
  · exact slice_spec slice14_340 j (by omega) h400
  by_cases h432 : j < 432
  · exact slice_spec slice14_400 j (by omega) h432
  by_cases h464 : j < 464
  · exact slice_spec slice14_432 j (by omega) h464
  by_cases h504 : j < 504
  · exact slice_spec slice14_464 j (by omega) h504
  by_cases h536 : j < 536
  · exact slice_spec slice14_504 j (by omega) h536
  by_cases h568 : j < 568
  · exact slice_spec slice14_536 j (by omega) h568
  by_cases h600 : j < 600
  · exact slice_spec slice14_568 j (by omega) h600
  by_cases h632 : j < 632
  · exact slice_spec slice14_600 j (by omega) h632
  exact slice_spec slice14_632 j (by omega) (by omega)

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
