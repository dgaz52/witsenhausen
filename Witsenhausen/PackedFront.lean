module
public import Witsenhausen.TripleSpan
public import Witsenhausen.FastBinaryWord
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
open Batch DP

structure Frame where
  base : ℕ
  cap : ℕ
  row : ℕ → ℕ

def raw (R : ℕ → Frame) : Raw where
  base j a := lane a.val (R j).base
  cap j a := lane a.val (R j).cap
  row j a := (R j).row a.val

def key (x r : ℕ) := Nat.land (Nat.shiftRight x (Nat.mul 10 r)) 1023

noncomputable def marks (x n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun r acc =>
    Nat.lor acc (Nat.shiftLeft (2^60) (Nat.mul 64 (key x r)))) n

theorem hit {x n b : ℕ} (h : lane b (marks x n) ≠ 0) :
    ∃ i < n, key x i = b := by
  induction n with
  | zero => exact False.elim (h (by simp [marks,lane]))
  | succ n ih =>
    by_cases e : key x n = b
    · exact ⟨n,by omega,e⟩
    have h0 : lane b ((2^60) <<< (64 * key x n)) = 0 := by
      rw [lane_up]
      split
      · rfl
      · obtain ⟨j,hj⟩ : ∃ j, b-key x n = j+1 := ⟨b-key x n-1,by omega⟩
        rw [hj,lane_succ_of_lt j (by decide : 2^60 < 2^64)]
    change lane b (marks x n ||| ((2^60) <<< (64*key x n))) ≠ 0 at h
    rw [lane_lor,h0,Nat.or_zero] at h
    obtain ⟨i,hi,he⟩ := ih h
    exact ⟨i,by omega,he⟩

noncomputable def decode (x n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun r acc =>
    let e := Tri.atWord r x
    Nat.lor acc (Nat.shiftLeft (Nat.shiftRight e 11) (Nat.mul 64 (Nat.land e 2047)))) n

def expense (effort fee a b : ℕ) :=
  lane b effort + lane (203+b-a) fee

noncomputable def nearTest (S D : Frame) (j effort fee : ℕ) (tri mix : ℤ → ℕ)
    (a b : ℕ) :=
  let g := ((203+b-a:ℕ):ℤ)
  Raw.test (lane a S.base) (lane b D.base) (expense effort fee a b)
    (lane a S.cap) (S.row a) (D.row b) (tri g) (mix g) j g

noncomputable def rowTest (S D : Frame) (j effort fee : ℕ) (tri mix : ℤ → ℕ)
    (a x n : ℕ) :=
  let v := lane a S.base
  let w := S.row a
  let c := lane a S.cap
  let capCheck := below 269 (w % 2^(64*269)) (laneRepL 1 269 * min (2^63-1) c)
  capCheck && runRow a v effort fee (if j = 0 then 0 else w) D.base D.cap (marks x n) &&
    batch (fun i => nearTest S D j effort fee tri mix a (key x i)) n

structure Step (R : Raw) (T : Tables) (j : ℕ) (a b : Symbol) : Prop where
  pair : R.base (j+1) b ≤ incoming T R.labels j a b none
  close : near T R.labels j a b → ∀ t, window t → ∀ q, allowed (j+1) t q →
    R.base (j+1) b + extra R.labels (j+1) b t q ≤ localBound T R.labels j a b t q

variable {R : ℕ → Frame} {T : Tables} {j effort fee : ℕ} {tri mix : ℤ → ℕ}

theorem row_sound (hm : Match (raw R) T j effort fee (R (j+1)).base (R (j+1)).cap)
    (ht : ∀ g, Raw.tripleOk T j g (tri g))
    (hx : ∀ g, Raw.mixedOk T j g (mix g))
    {a b : Symbol} (ha : a ≠ overflow) (hb : b ≠ overflow) (hs : 0 ≤ spacing a b)
    {x n : ℕ} (hr : rowTest (R j) (R (j+1)) j effort fee tri mix a.val x n = true) :
    Step (raw R) T j a b := by
  simp only [rowTest,Bool.and_eq_true] at hr
  have p := runRow_sound (marks:=marks x n) hm ha hb hr.1.1 hr.1.2 hs
  refine ⟨p.1,fun h => ?_⟩
  obtain ⟨i,hi,he⟩ := hit (p.2 h)
  have e := batch_spec hr.2 hi
  have hg : spacing a b = ((203+b.val-a.val:ℕ):ℤ) := by
    unfold spacing at hs ⊢
    rw [ite_eq_right (not_or_intro ha hb)] at hs ⊢
    omega
  have hf : expense effort fee a.val b.val ≤ DP.common T (j+1) a b := by
    rw [DP.common,ite_eq_right (not_or_intro ha hb),hg,Int.toNat_natCast]
    have := regular hb
    exact Nat.add_le_add (hm.cost b hb) (hm.binary _ (by omega))
  unfold nearTest at e
  rw [he,← hg] at e
  exact Raw.test_sound (R:=raw R) hf (ht _) (hx _) e

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
