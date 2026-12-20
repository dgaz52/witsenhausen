module
public import Witsenhausen.NamedPrecision
@[expose] public section
open MeasureTheory Filter Topology Real
namespace Witsenhausen.Numeric.Named

theorem envelope {l : ℝ} {m S τ : ℚ} (hm : 0 < m) (hl : (m:ℝ) ≤ l)
    (hS : (τ:ℝ) ≤ S) (s : ℕ → Bool) (x : ℝ) :
    |f_min l (BParam τ) (HParam τ) (stringToCode s) x| ≤ 2*|x|+controlCap m S := by
  have hm' := (Rat.cast_pos (K := ℝ)).mpr hm
  have hl' := hm'.trans_le hl
  have hB : BParam τ ≤ BParam S := Nat.ceil_mono (by linarith : 2+2*(τ:ℝ) ≤ 2+2*(S:ℝ))
  have hD : DParam τ ≤ DParam S + 4 := by
    apply le_trans _ (le_add_of_nonneg_right (by norm_num))
    unfold DParam
    gcongr
  have h1 := minimizer_abs_le hl' (DParam_pos τ).le (R_c_nonneg _ _ _)
    (R_c_zero_le (BParam_nonneg τ) _ (stringToCode_mem_codeCube s))
    (f_min_isMinOn hl' (BParam_nonneg τ) (HParam τ) (stringToCode_mem_codeCube s) x)
  have hp := DParam_pos τ
  apply h1.trans
  apply add_le_add_right
  apply le_trans _ (cap_bound hm S)
  gcongr
  exact hp.le.trans hD

variable {k σ : ℝ} {f g : ℚ → ℚ} {m : ℚ}

theorem deviation (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hm : 0 < m) (hmk : (m:ℝ) ≤ k) (hms : (m:ℝ) ≤ σ)
    {j R h : ℕ} (hw : safe m (coarse g) (controlCap m (coarse g)) R (tol h) (tol j) = true)
    (s : ℕ → Bool) :
    let l := axis f g f j
    let τ := axis f g g j
    let c := stringToCode s
    let F := fun u => f_min k (BParam τ) (HParam τ) c (σ*u)
    dev (exactState l τ s) F ≤
      4*(capQ (coarse g) m (controlCap m (coarse g)) R (tol h):ℝ) := by
  intro l τ c F
  have w := window hk hs hf hg j
  have hm' := (Rat.cast_pos (K := ℝ)).mpr hm
  have hτ : (τ:ℝ) ≤ coarse g := w.upper.trans (coarse_bound hg)
  have hh := (Rat.cast_pos (K := ℝ)).mpr (tol_pos h)
  have hC := (sqrt_nonneg _).trans (cap_bound hm (coarse g))
  have hL : (l:ℝ)-k ≤ tol j := axis_precision hf f g j
  have hS := (Rat.cast_pos (K := ℝ)).mpr (coarse_pos g)
  have h0 := (Rat.cast_pos (K := ℝ)).mpr (tol_pos j)
  have he := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true hw)
  push_cast at he
  have hp : 0 < (tol h:ℝ)-(tol j:ℝ)*R :=
    pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) he) hm'.le
  rw [cap_cast]
  exact state_parameter_bound hk w.bound hm' hms w.lower hτ (Nat.cast_nonneg R) hh hC
    (BParam_nonneg τ) (stringToCode_mem_codeCube s) (envelope hm hmk hτ s)
    (envelope hm (hmk.trans w.bound) hτ s) (axis_precision hg f g j)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hL (by positivity))
      (he.trans_le (mul_le_mul_of_nonneg_right hmk hp.le)))

def trial (f g : ℚ → ℚ) (m ε : ℚ) (R h j p n : ℕ) : Option Answer :=
  let S := coarse g
  let C := controlCap m S
  let l := axis f g f j
  let τ := axis f g g j
  if safe m S C R (tol h) (tol j) = true ∧
     8*capQ S m C R (tol h) < ε/2 ∧ 2*gridError l τ p < ε/2
  then query f g l τ p n else none

theorem trial_sound (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hm : 0 < m) (hmk : (m:ℝ) ≤ k) (hms : (m:ℝ) ≤ σ)
    {R h j p n : ℕ} {ε : ℚ} {A : Answer} (hout : trial f g m ε R h j p n = some A)
    {a b : ℝ → ℝ} (ha : controlAdmissible σ a b) (ho : controlCost k σ a b = controlMinCost k σ) :
    Measurable (A.first σ) ∧ (∫ u, (A.first σ (σ*u)-a (σ*u))^2 ∂stdGauss) < ε := by
  dsimp only [trial] at hout
  split at hout
  next htest =>
    obtain ⟨hw,he,hg'⟩ := htest
    obtain ⟨s,hv,hψ⟩ := (optimal_iff_path hk hs hf hg ha).mp ho
    let l := axis f g f j
    let τ := axis f g g j
    let F := fun u => f_min k (BParam τ) (HParam τ) (stringToCode s) (σ*u)
    have w := window hk hs hf hg j
    obtain ⟨hA,hA',hd⟩ := query_sound w.posL w.posT hout hv
    constructor
    · have eq : A.first σ = fun x => state A (x/σ) - x := by
        funext x
        rw [← normalized A hs, mul_div_cancel₀ _ hs.ne']
        ring
      rw [eq]
      fun_prop
    have hi : MemLp (exactState l τ s) 2 stdGauss :=
      minimizer_lp ((Rat.cast_pos (K := ℝ)).mpr w.posL) (BParam_nonneg τ) (stringToCode_mem_codeCube s)
    have hi' : MemLp F 2 stdGauss := minimizer_lp hk (BParam_nonneg τ) (stringToCode_mem_codeCube s)
    have ht := triangle (a := state A) (b := exactState l τ s) (c := F)
      (hA'.sub hi).integrable_sq (hi'.sub hi).integrable_sq
    have hd' := deviation hk hs hf hg hm hmk hms hw s
    have heq : dev F (exactState l τ s) = dev (exactState l τ s) F := by
      apply integral_congr_ae
      filter_upwards with u
      ring
    rw [heq] at ht
    have he' := (Rat.cast_lt (K := ℝ)).mpr he
    have hg'' := (Rat.cast_lt (K := ℝ)).mpr hg'
    push_cast at he' hg''
    have hval : (∫ u, (A.first σ (σ*u)-a (σ*u))^2 ∂stdGauss) = dev (state A) F := by
      apply integral_congr_ae
      filter_upwards [(hψ j).1] with u hu
      rw [← normalized A hs, show F u = σ*u+a (σ*u) from hu.symm]
      ring
    rw [hval]
    dsimp only at hd'
    unfold l τ at ht
    linarith only [he',hg'',hd,hd',ht]
  next => contradiction

end Witsenhausen.Numeric.Named
