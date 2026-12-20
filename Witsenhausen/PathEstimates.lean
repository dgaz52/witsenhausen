module

public import Witsenhausen.FirstError
public import Witsenhausen.CoupledError
public import Witsenhausen.RowStability
public import Witsenhausen.UniformRecovery

@[expose] public section

/-!
# Explicit mean-square estimates for a policy path

The radius, grid cutoff and stage tolerance are those used by the actual
tables. Both action errors use the same source and noise coordinates.
-/

open MeasureTheory
namespace Witsenhausen.FiniteRule
open Numeric
set_option linter.concreteInstances false
variable [Family]

noncomputable def rowBound (k σ : ℝ) (p : ℕ) : ℝ :=
  let R : ℝ := stageR k σ p
  let C := Real.sqrt (DParam σ / k)
  let h := Real.sqrt (stageEta p / k)
  let A := max (stageT k σ p : ℝ) (2*(σ*R+h) + C)
  2*A*(4*A*h/σ + 4*h) + (24*σ^2 + 4*C^2)*Real.exp (-R^2/4)

noncomputable def jointBound (k σ : ℝ) (p : ℕ) : ℝ :=
  let R : ℝ := stageR k σ p
  let C := Real.sqrt ((DParam σ + 4) / k)
  let K := 8*σ + 4 + (4*C + 2*(BParam σ : ℝ))
  let L := ((stageS k σ p : ℝ) + 2*σ)^2
  let δ := stageEta p / (2 * (stageW k σ p : ℝ))
  rowBound k σ p + (2*δ^2 + 2*L^2 * rowBound k σ p + 6*K^2 * Real.exp (-R^2/4))

omit [Family] in
private theorem f_envelope {k σ : ℝ} (hk : 0 < k) (s : ℕ → Bool) (x : ℝ) :
    |f_min k (BParam σ) (HParam σ) (stringToCode s) x| ≤
      2*|x| + Real.sqrt (DParam σ / k) :=
  minimizer_abs_le hk (DParam_pos σ).le (R_c_nonneg _ _ _)
    (R_c_zero_le (BParam_nonneg σ) _ (stringToCode_mem_codeCube s))
    (f_min_isMinOn hk (BParam_nonneg σ) _ (stringToCode_mem_codeCube s) x)

theorem row_error {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ) (p : ℕ) (s : ℕ → Bool) :
    let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
    let g := rowPolicy k σ p (stringToRect k σ p s)
    (∫ u, (g (σ*u) - f (σ*u))^2 ∂stdGauss) ≤ rowBound k σ p := by
  intro f g
  have he := stageEta_pos p
  apply first_mse_bound (h := Real.sqrt (stageEta p / k)) hs (Nat.cast_nonneg _)
    (by positivity) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    (f_min_mono hk (BParam_nonneg σ) _ (stringToCode_mem_codeCube s))
    (measurable_rowPolicy _ _ _ _) (f_envelope hk s) (row_abs_grid k σ p s) _
    (fun x hx => row_sandwich hk hs p s hx)
  intro u hu
  unfold rowPolicy
  rw [mul_div_cancel_left₀ _ hs.ne']
  exact ite_eq_right (fun h => hu.not_ge (abs_le.mpr h))

theorem joint_path_estimate {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ)
    {p : ℕ} (hp : 1 ≤ p) (s : ℕ → Bool)
    (hlip : ∀ x y : ℝ, |x| ≤ (stageS k σ p : ℝ) → |y| ≤ (stageS k σ p : ℝ) →
      |g_c (BParam σ) (HParam σ) (stringToCode s) x -
        g_c (BParam σ) (HParam σ) (stringToCode s) y| ≤
        ((stageS k σ p : ℝ) + 2*σ)^2 * |x-y|) :
    jointError σ ((pathRow k σ s p).first σ) (pathRow k σ s p).second
      (fun x => f_min k (BParam σ) (HParam σ) (stringToCode s) x - x)
      (fun y => -g_c (BParam σ) (HParam σ) (stringToCode s) y) ≤ jointBound k σ p := by
  let r := stringToRect k σ p s
  let f := f_min k (BParam σ) (HParam σ) (stringToCode s)
  let g := rowPolicy k σ p r
  let G := g_c (BParam σ) (HParam σ) (stringToCode s)
  let P := g_c (BParam σ) (HParam σ) (repCode (stageM k σ p) (stageL k σ p) r)
  let Z := fun q : ℝ × ℝ => G (f (σ*q.1) + q.2) - P (g (σ*q.1) + q.2)
  let R : ℝ := stageR k σ p
  let T : ℝ := stageT k σ p
  let S : ℝ := stageS k σ p
  let C := Real.sqrt ((DParam σ + 4) / k)
  let K := 8*σ + 4 + (4*C + 2*(BParam σ : ℝ))
  let L := (S + 2*σ)^2
  let δ := stageEta p / (2 * (stageW k σ p : ℝ))
  have hR : 1 ≤ R := by unfold R; exact_mod_cast (show 1 ≤ stageR k σ p by have := stageR_ge_two k σ p; omega)
  have hD := first_mse_integrable (σ := σ)
    (f_min_mono hk (BParam_nonneg σ) (HParam σ) (stringToCode_mem_codeCube s))
    (measurable_rowPolicy k σ p r) (f_envelope hk s) (row_abs_grid k σ p s)
  have hlocal (u v : ℝ) (hu : |u| ≤ R) (hv : |v| ≤ R) :
      |Z (u,v)| ≤ δ + L * |g (σ*u) - f (σ*u)| := by
    have hS : S = T + R := by simp [S,T,R,stageS]
    have hf : |f (σ*u)| ≤ T := by
      have e := f_envelope (σ := σ) hk s (σ*u)
      rw [abs_mul,abs_of_pos hs] at e
      linarith only [e,stageT_gt hk hs p,mul_le_mul_of_nonneg_left hu hs.le]
    have hx : |g (σ*u) + v| ≤ S := (abs_add_le _ _).trans
      (hS.symm ▸ add_le_add (row_abs_grid k σ p s _) hv)
    have hy : |f (σ*u) + v| ≤ S := (abs_add_le _ _).trans (hS.symm ▸ add_le_add hf hv)
    have hd : |G (g (σ*u) + v) - P (g (σ*u) + v)| ≤ δ :=
      (abs_g_c_sub_lt_of_inRect k σ p (stringToCode_mem_codeCube s)
        (inRect_stringToRect k σ p s) hx).le
    have hl := hlip _ _ hx hy
    rw [add_sub_add_right_eq_sub, abs_sub_comm] at hl
    exact (abs_sub_le _ (G (g (σ*u) + v)) _).trans ((add_le_add hl hd).trans_eq (add_comm _ _))
  have hglobal (u v : ℝ) (h : R < max |u| |v|) : |Z (u,v)| ≤ K * max |u| |v| := by
    let m := max |u| |v|
    have hm : 1 ≤ m := hR.trans h.le
    have hB := BParam_nonneg σ
    have hc : 0 ≤ C := Real.sqrt_nonneg _
    have hg : |g (σ*u)| ≤ 2*|σ*u| + C := abs_rowPolicy_le hk hs hp r _
    have hf : |f (σ*u)| ≤ 2*|σ*u| + C :=
      (f_envelope hk s _).trans (by gcongr; unfold C; gcongr; linarith)
    have h1 : |G (f (σ*u)+v)| ≤ 2*|f (σ*u)+v| + BParam σ := abs_clippedDecoder_le hB _ _ _ _
    have h2 : |P (g (σ*u)+v)| ≤ 2*|g (σ*u)+v| + BParam σ := abs_clippedDecoder_le hB _ _ _ _
    have hz : |Z (u,v)| ≤ 8*|σ*u| + 4*|v| + (4*C+2*(BParam σ : ℝ)) := by
      apply (abs_sub _ _).trans
      linarith only [hf,hg,h1,h2,abs_add_le (f (σ*u)) v,abs_add_le (g (σ*u)) v]
    rw [abs_mul,abs_of_pos hs] at hz
    unfold K
    linarith only [hz, mul_le_mul_of_nonneg_left (le_max_left |u| |v|) hs.le,
      le_max_right |u| |v|,mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*C+2*(BParam σ : ℝ) by positivity)]
  have he := coupled_square_bound hR hD hlocal hglobal
  have hr := row_error hk hs p s
  rw [pathFirst_eq]
  unfold jointError pathFirst Answer.second
  simp only [sub_sub_sub_cancel_right,add_sub_cancel,neg_sub_neg]
  exact add_le_add hr (he.trans (add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hr (by positivity)) _) _))

end Witsenhausen.FiniteRule
