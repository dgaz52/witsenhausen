module
public import Witsenhausen.LayerProof
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
open Batch DP

noncomputable def padded (k i : ℕ) :=
  effortColumn k i ||| ((2^63-1) <<< (64*721))

theorem pad_ok (k i : ℕ) (b : Symbol) :
    lane (min 720 b.val) (padded k i) ≤ (nodeData k).effort i b := by
  rw [padded,lane_lor,lane_up,ite_eq_left (by omega : min 720 b.val < 721),Nat.or_zero]
  exact effort_pay k i b

variable {S D : Frame} {j fee k : ℕ} {tri mix : ℤ → ℕ} {M : ℕ → ℕ × ℕ}

theorem padded_layer
    (hfee : ∀ t ≤ 923, lane t fee ≤ (nodeData k).binary (j+1) t)
    (ht : ∀ g, Raw.tripleOk (nodeData k) j g (tri g))
    (hx : ∀ g, Raw.mixedOk (nodeData k) j g (mix g))
    (he : overflowTest S D (padded k (j+1)) = true)
    (h : Band S D j (padded k (j+1)) fee tri mix M 0 721) :
    Certified k j S D := by
  intro R h1 h2 a b hs
  subst S D
  by_cases ho : a = overflow ∨ b = overflow
  · exact overflow_sound he (pad_ok k (j+1)) ho
  obtain ⟨ha,hb⟩ := not_or.mp ho
  have hm : Match (raw R) (nodeData k) j (padded k (j+1)) fee
      (R (j+1)).base (R (j+1)).cap := by
    refine ⟨fun c hc => ?_,hfee,fun _ _ => rfl,fun _ _ => rfl⟩
    have hc' := regular hc
    simpa only [min_eq_right (show c.val ≤ 720 by omega)] using pad_ok k (j+1) c
  exact row_sound hm ht hx ha hb hs (h _ (Nat.zero_le _) (regular ha))

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Front
