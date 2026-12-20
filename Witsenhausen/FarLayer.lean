module
public import Witsenhausen.FarEdges
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
open Batch DP

noncomputable def runRow (a prev effort fee raw dst cap marks : ℕ) :=
  let b := a-203
  let g := 203-a
  far (721-b) prev (cut effort b) (cut fee g) (cut (expand raw) g)
    (cut dst b) (cut cap b) (cut marks b)

structure Match (R : Raw) (T : Tables) (j effort fee dst cap : ℕ) : Prop where
  cost : ∀ b : Symbol, b ≠ overflow → lane b.val effort ≤ T.effort (j+1) b
  binary : ∀ t ≤ 923, lane t fee ≤ T.binary (j+1) t
  base : ∀ b : Symbol, b ≠ overflow → R.base (j+1) b = lane b.val dst
  ceiling : ∀ b : Symbol, b ≠ overflow → R.cap (j+1) b = lane b.val cap

theorem regular {b : Symbol} (h : b ≠ overflow) : b.val < 721 := by
  have : b.val ≠ 721 := fun e => h (Fin.ext e)
  omega

def pay (R : Raw) (j : ℕ) (a : Symbol) := if j = 0 then 0 else R.row j a

theorem pay_le {R : Raw} {j : ℕ} {a : Symbol} (ho : R.capOk j a = true)
    (g : ℕ) : lane g (expand (pay R j a)) ≤ extra R.labels j a g none := by
  rw [expand_eq]
  split
  · rename_i h
    by_cases hj : j = 0
    · simp [pay,hj,lane]
    rw [pay,ite_eq_right hj,Raw.extra_eq ho hj _ h]
  · exact Nat.zero_le _

theorem runRow_sound {R : Raw} {T : Tables} {j effort fee dst cap marks : ℕ}
    (hm : Match R T j effort fee dst cap)
    {a b : Symbol} (ha : a ≠ overflow) (hb : b ≠ overflow)
    (ho : R.capOk j a = true)
    (hr : runRow a.val (R.base j a) effort fee (pay R j a) dst cap marks = true)
    (hs : 0 ≤ spacing a b) :
    R.base (j+1) b ≤ incoming T R.labels j a b none ∧
    (near T R.labels j a b → lane b.val marks ≠ 0) := by
  have haa := regular ha
  have hbb := regular hb
  have he : spacing a b = 203 + (b.val:ℤ) - a.val := by
    rw [spacing,ite_eq_right (not_or_intro ha hb)]
  let i := b.val-(a.val-203)
  have hi : i < 721-(a.val-203) := by unfold i;omega
  unfold runRow at hr
  dsimp only at hr
  have u := far_sound hr hi
  let t := (spacing a b).toNat
  have ht : t ≤ 923 := by unfold t;omega
  have eq : (t:ℤ) = spacing a b := Int.toNat_of_nonneg hs
  have e := pay_le ho t
  rw [eq] at e
  simp only [lane_cut,show a.val-203+i=b.val by unfold i;omega,
    show 203-a.val+i=t by unfold i t;omega] at u
  have hv : R.base j a + lane t (expand (pay R j a)) + (lane b.val effort + lane t fee) ≤
      incoming T R.labels j a b none := by
    rw [incoming,DP.common,ite_eq_right (not_or_intro ha hb)]
    exact Nat.add_le_add (Nat.add_le_add_left e _) (Nat.add_le_add (hm.cost b hb) (hm.binary t ht))
  refine ⟨(hm.base b hb).le.trans (u.1.trans hv),?_⟩
  intro hn hz
  apply (not_lt_of_ge ((u.2 hz).trans hv))
  change incoming T R.labels j a b none < R.base (j+1) b + R.cap (j+1) b at hn
  rwa [hm.base b hb,hm.ceiling b hb] at hn

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
