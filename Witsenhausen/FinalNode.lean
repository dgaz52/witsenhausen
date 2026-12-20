module
public import Witsenhausen.PaddedLayer
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
open DP Batch

theorem blank (k j : ℕ) (g : ℤ) :
    Raw.mixedOk (nodeData k) j g 0 := by
  intro l _
  simp [lane]

theorem close_node (R : ℕ → Frame) (goal : ℕ) (k : ℕ)
    (h : ∀ j < 18, Certified k j (R j) (R (j+1)))
    (first : below 721 (R 0).base (padded k 0) = true)
    (over : lane 721 (R 0).base ≤ lane 720 (padded k 0))
    (last : below 722 (laneRepL goal 722) (R 18).base = true)
    (small : goal < 2^64) : Certificate (nodeData k) (raw R).labels goal := by
  refine ⟨?_,fun j hj a b hg => (h j hj R rfl rfl a b hg).pair,
    fun j hj a b hg hn c hc q hq => (h j (by omega) R rfl rfl a b hg).close hn _ hc q hq,?_⟩
  · intro a
    refine le_trans ?_ (pad_ok k 0 a)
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
