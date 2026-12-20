module
public import Witsenhausen.FinalNode
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
open DP Batch

theorem lane_ext {x y : ℕ} (e : ∀ i, lane i x = lane i y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro b
  have h := congrArg (fun v => Nat.testBit v (b%64)) (e (b/64))
  rwa [testBit_lane,testBit_lane,show decide (b%64 < 64) = true by exact decide_eq_true (Nat.mod_lt b (by decide)),Bool.true_and,
    Bool.true_and,show 64*(b/64)+b%64=b by omega] at h

noncomputable def times (x n : ℕ) := laneRepL 1 n * min (2^61-1) x

noncomputable def fourPack (f : Option Bin → ℕ) :=
  times (f (some 0)) 8 ||| (times (f (some 1)) 3 <<< (64*8)) |||
    (times (f (some 2)) 3 <<< (64*11)) ||| (times (f (some 3)) 3 <<< (64*14))

theorem times_lane (x n i : ℕ) :
    lane i (times x n) = if i < n then min (2^61-1) x else 0 := by
  have hx : min (2^61-1) x < 2^64 := by omega
  rw [times,laneRepL_scalar hx n |>.symm,lane_laneRepL hx]

set_option maxHeartbeats 1500000 in
theorem fourPack_eq (f : Option Bin → ℕ) :
    fourPack f = fields 17 (fun i => f (bucket i)) := by
  apply lane_ext
  intro i
  rw [fields_spec]
  simp only [fourPack,lane_lor,lane_up,times_lane]
  by_cases hi : i < 17
  · interval_cases i <;> norm_num [bucket]
  · simp [hi,show ¬i<8 by omega,show ¬i<11 by omega,show ¬i<14 by omega,
      show ¬i-8<3 by omega,show ¬i-11<3 by omega,show ¬i-14<3 by omega]

noncomputable def quickOld (j cap row : ℕ) (g : ℤ) :=
  if j = 0 ∨ g < 400 ∨ 600 < g then 0 else
    fourPack fun p => Raw.readField j cap row g p - Raw.readField j cap row g none

theorem quickOld_eq (j cap row : ℕ) (g : ℤ) : quickOld j cap row g = Raw.old j cap row g := by
  simp only [quickOld,Raw.old,fourPack_eq]

noncomputable def direct (prev next fee cap row out tw mw j : ℕ) (g : ℤ) : Bool :=
  let received := Nat.add (Nat.add prev (Raw.readField j cap row g none)) fee
  let d := Nat.sub received next
  Nat.ble next received && below 1073 out
    (Nat.mul (laneRepL 1 1073) (min (2^61-1) d) + quickOld j cap row g + (tw + mw))

noncomputable def nearQuick (S D : Frame) (j effort fee : ℕ) (tri mix : ℤ → ℕ)
    (a b : ℕ) :=
  let g := ((203+b-a:ℕ):ℤ)
  direct (lane a S.base) (lane b D.base) (expense effort fee a b)
    (lane a S.cap) (S.row a) (D.row b) (tri g) (mix g) j g

noncomputable def rowQuick (S D : Frame) (j effort fee : ℕ) (tri mix : ℤ → ℕ)
    (a x n : ℕ) :=
  let v := lane a S.base
  let w := S.row a
  let c := lane a S.cap
  let capCheck := below 269 (w % 2^(64*269)) (laneRepL 1 269 * min (2^63-1) c)
  capCheck && runRow a v effort fee (if j = 0 then 0 else w) D.base D.cap (marks x n) &&
    batch (fun i => nearQuick S D j effort fee tri mix a (key x i)) n

noncomputable def fastRun (S D : Frame) (j effort fee : ℕ) (tri mix : ℤ → ℕ)
    (M : ℕ → ℕ × ℕ) (lo n : ℕ) :=
  batch (fun r =>
    let a := Nat.add lo r
    let e := M a
    rowQuick S D j effort fee tri mix a e.1 e.2) n


theorem quickChecked {S D : Frame} {j effort fee lo n : ℕ} {tri mix : ℤ → ℕ}
    {M : ℕ → ℕ × ℕ} (h : fastRun S D j effort fee tri mix M lo n = true) :
    Band S D j effort fee tri mix M lo (lo+n) := by
  apply checked
  simpa only [fastRun,run,rowQuick,rowTest,nearQuick,nearTest,direct,Raw.test,quickOld_eq] using h

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
