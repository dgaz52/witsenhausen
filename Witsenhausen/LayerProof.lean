module
public import Witsenhausen.FrontFinish
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
open DP Batch

def Band (S D : Frame) (j effort fee : ℕ) (tri mix : ℤ → ℕ)
    (M : ℕ → ℕ × ℕ) (lo hi : ℕ) :=
  ∀ a, lo ≤ a → a < hi →
    rowTest S D j effort fee tri mix a (M a).1 (M a).2 = true

noncomputable def run (S D : Frame) (j effort fee : ℕ) (tri mix : ℤ → ℕ)
    (M : ℕ → ℕ × ℕ) (lo n : ℕ) :=
  batch (fun r =>
    let a := Nat.add lo r
    let e := M a
    rowTest S D j effort fee tri mix a e.1 e.2) n

variable {S D : Frame} {j effort fee lo hi mid k n : ℕ} {tri mix : ℤ → ℕ} {M : ℕ → ℕ × ℕ}

theorem Band.append (a : Band S D j effort fee tri mix M lo mid)
    (b : Band S D j effort fee tri mix M mid hi) : Band S D j effort fee tri mix M lo hi := by
  intro i hl hh
  by_cases h : i < mid
  · exact a i hl h
  exact b i (by omega) hh

theorem checked (h : run S D j effort fee tri mix M lo n = true) :
    Band S D j effort fee tri mix M lo (lo+n) := by
  intro i hl hh
  have e := batch_spec h (i:=i-lo) (by omega)
  simpa only [show Nat.add lo (i-lo) = i from Nat.add_sub_of_le hl] using e

def Certified (k j : ℕ) (S D : Frame) :=
  ∀ R : ℕ → Frame, R j = S → R (j+1) = D →
  ∀ a b : Symbol, 0 ≤ spacing a b → Step (raw R) (nodeData k) j a b

theorem layer
    (hfee : ∀ t ≤ 923, lane t fee ≤ (nodeData k).binary (j+1) t)
    (ht : ∀ g, Raw.tripleOk (nodeData k) j g (tri g))
    (hx : ∀ g, Raw.mixedOk (nodeData k) j g (mix g))
    (he : overflowTest S D (effortColumn k (j+1)) = true)
    (h : Band S D j (effortColumn k (j+1)) fee tri mix M 0 721) :
    Certified k j S D := by
  intro R h1 h2 a b hs
  subst S D
  by_cases ho : a = overflow ∨ b = overflow
  · exact overflow_sound he (effort_pay k (j+1)) ho
  obtain ⟨ha,hb⟩ := not_or.mp ho
  have hm : Match (raw R) (nodeData k) j (effortColumn k (j+1)) fee
      (R (j+1)).base (R (j+1)).cap := by
    refine ⟨fun c hc => ?_,hfee,fun _ _ => rfl,fun _ _ => rfl⟩
    have hc' := regular hc
    simpa only [min_eq_right (show c.val ≤ 720 by omega)] using effort_pay k (j+1) c
  exact row_sound hm ht hx ha hb hs (h _ (Nat.zero_le _) (regular ha))

theorem assemble (R : ℕ → Frame) (goal : ℕ) (k : ℕ)
    (h : ∀ j < 18, Certified k j (R j) (R (j+1)))
    (first : below 721 (R 0).base (effortColumn k 0) = true)
    (over : lane 721 (R 0).base ≤ lane 720 (effortColumn k 0))
    (last : below 722 (laneRepL goal 722) (R 18).base = true)
    (small : goal < 2^64) : Certificate (nodeData k) (raw R).labels goal := by
  refine ⟨?_,fun j hj a b hg => (h j hj R rfl rfl a b hg).pair,
    fun j hj a b hg hn c hc q hq => (h j (by omega) R rfl rfl a b hg).close hn _ hc q hq,?_⟩
  · intro a
    refine le_trans ?_ (effort_pay k 0 a)
    by_cases ha : a = overflow
    · subst a; exact over
    have := regular ha
    rw [min_eq_right (by omega : a.val ≤ 720)]
    exact below_sound first _ this
  · intro b
    have e := below_sound last _ b.isLt
    rw [lane_laneRepL small,ite_eq_left b.isLt] at e
    exact e

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
