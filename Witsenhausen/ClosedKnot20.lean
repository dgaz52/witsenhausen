module
public import Witsenhausen.RowDone20J0
public import Witsenhausen.RowDone20J1
public import Witsenhausen.RowDone20J2
public import Witsenhausen.RowDone20J3
public import Witsenhausen.RowDone20J4
public import Witsenhausen.RowDone20J5
public import Witsenhausen.RowDone20J6
public import Witsenhausen.RowDone20J7
public import Witsenhausen.RowDone20J8
public import Witsenhausen.RowDone20J9
public import Witsenhausen.RowDone20J10
public import Witsenhausen.RowDone20J11
public import Witsenhausen.RowDone20J12
public import Witsenhausen.RowDone20J13
public import Witsenhausen.RowDone20J14
public import Witsenhausen.RowDone20J15
public import Witsenhausen.RowDone20J16
public import Witsenhausen.RowDone20J17
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front.K20
open Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable def frames (i : ℕ) :=
  if i = 0 then f0 else
  if i = 1 then f1 else
  if i = 2 then f2 else
  if i = 3 then f3 else
  if i = 4 then f4 else
  if i = 5 then f5 else
  if i = 6 then f6 else
  if i = 7 then f7 else
  if i = 8 then f8 else
  if i = 9 then f9 else
  if i = 10 then f10 else
  if i = 11 then f11 else
  if i = 12 then f12 else
  if i = 13 then f13 else
  if i = 14 then f14 else
  if i = 15 then f15 else
  if i = 16 then f16 else
  if i = 17 then f17 else
  f18

theorem steps (j : ℕ) (hj : j < 18) : Certified 20 j (frames j) (frames (j+1)) := by
  interval_cases j
  · exact done0
  · exact done1
  · exact done2
  · exact done3
  · exact done4
  · exact done5
  · exact done6
  · exact done7
  · exact done8
  · exact done9
  · exact done10
  · exact done11
  · exact done12
  · exact done13
  · exact done14
  · exact done15
  · exact done16
  · exact done17

theorem complete : Certificate (nodeData 20) (raw frames).labels (nodeGoal 20) :=
  close_node frames _ _ steps (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front.K20
