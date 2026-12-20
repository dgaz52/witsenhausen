module
public import Witsenhausen.BenchmarkUpper
public import Witsenhausen.ClosedKnot00
public import Witsenhausen.ClosedKnot01
public import Witsenhausen.ClosedKnot02
public import Witsenhausen.ClosedKnot03
public import Witsenhausen.ClosedKnot04
public import Witsenhausen.ClosedKnot05
public import Witsenhausen.ClosedKnot06
public import Witsenhausen.ClosedKnot07
public import Witsenhausen.ClosedKnot08
public import Witsenhausen.ClosedKnot09
public import Witsenhausen.ClosedKnot10
public import Witsenhausen.ClosedKnot11
public import Witsenhausen.ClosedKnot12
public import Witsenhausen.ClosedKnot13
public import Witsenhausen.ClosedKnot14
public import Witsenhausen.ClosedKnot15
public import Witsenhausen.ClosedKnot16
public import Witsenhausen.ClosedKnot17
public import Witsenhausen.ClosedKnot18
public import Witsenhausen.ClosedKnot19
public import Witsenhausen.ClosedKnot20
public import Witsenhausen.ClosedKnot21
public import Witsenhausen.ClosedKnot22
public import Witsenhausen.ClosedKnot23
public import Witsenhausen.ClosedKnot24
public import Witsenhausen.ClosedKnot25
public import Witsenhausen.ClosedKnot26
public import Witsenhausen.ClosedKnot27
public import Witsenhausen.ClosedKnot28
public import Witsenhausen.ClosedKnot29
public import Witsenhausen.ClosedKnot30
public import Witsenhausen.ClosedKnot31
public import Witsenhausen.ClosedKnot32
public import Witsenhausen.ClosedKnot33
public import Witsenhausen.ClosedKnot34
public import Witsenhausen.ClosedKnot35
public import Witsenhausen.ClosedKnot36
public import Witsenhausen.ClosedKnot37
public import Witsenhausen.ClosedKnot38
public import Witsenhausen.ClosedKnot39
public import Witsenhausen.ClosedKnot40
@[expose] public section

namespace Witsenhausen
open ChainCertificate.Rational.Fixed.Small.Potential
set_option maxHeartbeats 4000000 in
theorem benchmark_sharp_lower : 0.1561947 < controlMinCost (1/25) 5 := by
  apply sharp_lower
  intro k hk
  interval_cases k
  · exact ⟨_, Front.K00.complete⟩
  · exact ⟨_, Front.K01.complete⟩
  · exact ⟨_, Front.K02.complete⟩
  · exact ⟨_, Front.K03.complete⟩
  · exact ⟨_, Front.K04.complete⟩
  · exact ⟨_, Front.K05.complete⟩
  · exact ⟨_, Front.K06.complete⟩
  · exact ⟨_, Front.K07.complete⟩
  · exact ⟨_, Front.K08.complete⟩
  · exact ⟨_, Front.K09.complete⟩
  · exact ⟨_, Front.K10.complete⟩
  · exact ⟨_, Front.K11.complete⟩
  · exact ⟨_, Front.K12.complete⟩
  · exact ⟨_, Front.K13.complete⟩
  · exact ⟨_, Front.K14.complete⟩
  · exact ⟨_, Front.K15.complete⟩
  · exact ⟨_, Front.K16.complete⟩
  · exact ⟨_, Front.K17.complete⟩
  · exact ⟨_, Front.K18.complete⟩
  · exact ⟨_, Front.K19.complete⟩
  · exact ⟨_, Front.K20.complete⟩
  · exact ⟨_, Front.K21.complete⟩
  · exact ⟨_, Front.K22.complete⟩
  · exact ⟨_, Front.K23.complete⟩
  · exact ⟨_, Front.K24.complete⟩
  · exact ⟨_, Front.K25.complete⟩
  · exact ⟨_, Front.K26.complete⟩
  · exact ⟨_, Front.K27.complete⟩
  · exact ⟨_, Front.K28.complete⟩
  · exact ⟨_, Front.K29.complete⟩
  · exact ⟨_, Front.K30.complete⟩
  · exact ⟨_, Front.K31.complete⟩
  · exact ⟨_, Front.K32.complete⟩
  · exact ⟨_, Front.K33.complete⟩
  · exact ⟨_, Front.K34.complete⟩
  · exact ⟨_, Front.K35.complete⟩
  · exact ⟨_, Front.K36.complete⟩
  · exact ⟨_, Front.K37.complete⟩
  · exact ⟨_, Front.K38.complete⟩
  · exact ⟨_, Front.K39.complete⟩
  · exact ⟨_, Front.K40.complete⟩

theorem sharp_benchmark :
    0.1561947 < controlMinCost (1/25) 5 ∧
    controlMinCost (1/25) 5 < 0.16692231010542374877 :=
  ⟨benchmark_sharp_lower,UpperCertificate.benchmark_upper⟩

end Witsenhausen
