module

public import Witsenhausen.JointRecovery

@[expose] public section

/-!
# Quantitative row stability along the exact policy path

Changing the decoder to the exact one costs at most two stage tolerances
at each of the two comparison actions. Paired comparisons at shifted
inputs then cancel the unknown conditional risks.
-/

open MeasureTheory
namespace Witsenhausen

theorem shifted_minima {k η : ℝ} (hk : 0 < k) (he : 0 < η)
    {R f : ℝ → ℝ} (hf : ∀ x t, condLoss k R x (f x) ≤ condLoss k R x t)
    {x y : ℝ} (h : condLoss k R x y ≤ condLoss k R x (f x) + 8*η) :
    let d := Real.sqrt (η/k)
    f (x-d) - 4*d ≤ y ∧ y ≤ f (x+d) + 4*d := by
  intro d
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have heq : k * d^2 = η := by
    rw [show d^2 = η/k from Real.sq_sqrt (by positivity)]
    field_simp
  have cmp (t : ℝ) : condLoss k R x y ≤ condLoss k R x t + 8*η :=
    h.trans (add_le_add_left (hf x t) _)
  have h₁ := cmp (f (x-d))
  have h₂ := cmp (f (x+d))
  have h₃ := hf (x-d) y
  have h₄ := hf (x+d) y
  unfold condLoss at h₁ h₂ h₃ h₄
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*k*d by positivity)
    linarith only [h₁,h₃,heq]
  · apply le_of_mul_le_mul_left _ (show 0 < 2*k*d by positivity)
    linarith only [h₂,h₄,heq]

namespace FiniteRule
set_option linter.concreteInstances false
variable [Family]

theorem path_risk_difference {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    (p : ℕ) (s : ℕ → Bool) {t : ℝ} (ht : |t| ≤ (stageT k σ p : ℝ)) :
    let c := stringToCode s
    let d := repCode (stageM k σ p) (stageL k σ p) (stringToRect k σ p s)
    |R_c (BParam σ) (HParam σ) c t - R_c (BParam σ) (HParam σ) d t| ≤ 2*stageEta p := by
  intro c d
  have htail (v : ℕ → ℝ) (hv : v ∈ CodeCube) :
      let e := R_c (BParam σ) (HParam σ) v t -
        R_trunc (BParam σ) (HParam σ) (stageR k σ p) v t
      0 ≤ e ∧ e ≤ stageEta p := by
    have h := R_c_sub_R_trunc_le (R := (stageR k σ p : ℝ))
      (BParam_nonneg σ) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (HParam σ) hv ht
    have hnn : 0 ≤ (3*k*σ^2 + 2*DParam σ) *
        Real.exp (-((stageR k σ p : ℝ)^2)/4) := by
      have := DParam_pos σ
      positivity
    exact ⟨h.1, h.2.trans (by linarith only [hnn,stageR_T_tail_lt_eta hk hs p])⟩
  have h := abs_lt.mp (abs_R_trunc_sub_lt_of_inRect k σ p
    (stringToCode_mem_codeCube s) (inRect_stringToRect k σ p s) ht)
  obtain ⟨hc,hc'⟩ := htail c (stringToCode_mem_codeCube s)
  obtain ⟨hd,hd'⟩ := htail d (repCode_mem_codeCube _ _ _)
  exact abs_le.mpr ⟨by linarith only [h.1,hc,hd'], by linarith only [h.2,hd,hc']⟩

theorem row_abs_grid (k σ : ℝ) (p : ℕ) (s : ℕ → Bool) (x : ℝ) :
    |rowPolicy k σ p (stringToRect k σ p s) x| ≤ (stageT k σ p : ℝ) := by
  unfold rowPolicy
  split
  · exact abs_le.mpr (tMid_mem_Icc k σ p _)
  · simp

theorem row_sandwich {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    (p : ℕ) (s : ℕ → Bool) {x : ℝ} (hx : |x| ≤ σ * (stageR k σ p : ℝ)) :
    let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
    let g := rowPolicy k σ p (stringToRect k σ p s)
    let h := Real.sqrt (stageEta p / k)
    f (x-h) - 4*h ≤ g x ∧ g x ≤ f (x+h) + 4*h := by
  intro f g h
  let c := stringToCode s
  let d := repCode (stageM k σ p) (stageL k σ p) (stringToRect k σ p s)
  have hc := stringToCode_mem_codeCube s
  have hd : d ∈ CodeCube := repCode_mem_codeCube _ _ _
  have hf (z t : ℝ) : Q_c k (BParam σ) (HParam σ) c z (f z) ≤
      Q_c k (BParam σ) (HParam σ) c z t :=
    f_min_isMinOn hk (BParam_nonneg σ) _ hc z (Set.mem_univ t)
  apply shifted_minima hk (stageEta_pos p) (R := R_c (BParam σ) (HParam σ) c) hf
  have hb : |f x| ≤ 2 * |x| + Real.sqrt (DParam σ / k) :=
    minimizer_abs_le hk (DParam_pos σ).le (R_c_nonneg _ _ _) (R_c_zero_le (BParam_nonneg σ) _ hc)
      (f_min_isMinOn hk (BParam_nonneg σ) _ hc x)
  have ht : |f x| ≤ (stageT k σ p : ℝ) := by linarith [stageT_gt hk hs p]
  have hu := (abs_le.mp (path_risk_difference hk hs p s (row_abs_grid k σ p s x))).2
  have hv := (abs_le.mp (path_risk_difference hk hs p s ht)).1
  have hm : m_c k (BParam σ) (HParam σ) d x ≤ Q_c k (BParam σ) (HParam σ) d x (f x) := by
    rw [← Q_c_f_min_eq_m_c hk (BParam_nonneg σ) _ hd]
    exact f_min_isMinOn hk (BParam_nonneg σ) _ hd x (Set.mem_univ _)
  have hr := rowPolicy_condLoss_le hk hs p (stringToRect k σ p s) hx
  unfold Q_c condLoss at hr hm
  unfold condLoss
  linarith only [hu,hv,hm,hr]

end FiniteRule
end Witsenhausen
