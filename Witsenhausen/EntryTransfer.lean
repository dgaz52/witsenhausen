module

public import Witsenhausen.Schedule
public import Witsenhausen.RadiusTransfer

@[expose] public section


open MeasureTheory ProbabilityTheory
namespace Witsenhausen.Numeric

theorem mid_cast (R : ℕ) {n : ℕ} (i : Fin n) :
    (mid R i : ℝ) = cellMid R n i := by
  unfold mid cellMid
  push_cast
  rfl

private theorem mass_eq (R : ℕ) {n : ℕ} (i : Fin n) :
    stdGauss.real (Set.Ioc ((mid R i - R / (n:ℚ) : ℚ):ℝ)
      ((mid R i + R / (n:ℚ) : ℚ):ℝ)) = (stdGauss (cellSet R n i)).toReal := by
  have hl : ((mid R i - R / (n:ℚ) : ℚ):ℝ) = cellLeft R n i := by
    unfold mid cellLeft; push_cast; ring
  have hr : ((mid R i + R / (n:ℚ) : ℚ):ℝ) = cellRight R n i := by
    unfold mid cellRight; push_cast; ring
  rw [hl, hr]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hac : stdGauss ≪ volume := gaussianReal_absolutelyContinuous _ one_ne_zero
  apply hac.ae_le
  have ne (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [ne (cellLeft R n i),
    ne (cellRight R n i)] with x hx hy
  simp only [Set.mem_Ioc, cellSet]
  split
  · simp only [Set.mem_Ico]
    exact ⟨fun h => ⟨h.1.le, lt_of_le_of_ne h.2 hy⟩,
      fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2.le⟩⟩
  · rename_i h
    rw [cellRight_last_eq_L R n i h]
    simp only [Set.mem_Icc]
    exact ⟨fun u => ⟨u.1.le, u.2⟩,
      fun u => ⟨lt_of_le_of_ne u.1 (Ne.symm hx), u.2⟩⟩

private theorem accuracy_scale (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    let P := (k:ℝ)*((z.T:ℝ)+(σ:ℝ)*z.R)^2+(((3*z.T+2*z.R+BParam σ+1:ℕ):ℝ))^2
    2/(2:ℝ)^z.d < stageEta p / (8*(max 0 P+1)*z.cells) ∧
    2/(2:ℝ)^z.d < stageEta p / 8 := by
  let z := params k σ p
  have hR : 2 ≤ z.R := (radius_transfer k σ hk hs p).1
  have hn : 0 < z.nu := by
    change 0 < 2*z.R*2^(meshDepth k σ p z.H z.R z.T z.S z.W z.m)
    positivity
  have hc : z.cells = z.nu := max_eq_right hn
  let Q := k*(z.T+σ*z.R)^2+(z.W:ℚ)^2
  have h : 128*(z.nu:ℚ)*(Q+1)/tolerance p < 2^z.d := (depth_spec _ _).mp le_rfl
  have h' : 128*(z.nu:ℝ)*((Q:ℝ)+1)/stageEta p < 2^z.d := by
    rw [← tolerance_cast]; exact_mod_cast h
  have hη := stageEta_pos p
  rw [div_lt_iff₀ hη] at h'
  have hQ : 0 ≤ (Q:ℝ) := by unfold Q; positivity
  have hn' : 1 ≤ (z.nu:ℝ) := by exact_mod_cast hn
  have hW : 3*z.T+2*z.R+BParam σ+1 = z.W := by rw [← params_B k σ p]; rfl
  have hP : (k:ℝ)*((z.T:ℝ)+(σ:ℝ)*z.R)^2+(((3*z.T+2*z.R+BParam σ+1:ℕ):ℝ))^2 = (Q:ℝ) := by
    rw [hW]; unfold Q; push_cast; rfl
  dsimp only
  rw [hP, max_eq_right hQ, hc]
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) z.nu) hQ]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) z.nu) hQ]

theorem mass_transfer (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    let a := adaptiveStage k σ p
    ∀ i : Fin a.n,
    let P := (k:ℝ)*((z.T:ℝ)+(σ:ℝ)*z.R)^2+(((3*z.T+2*z.R+BParam σ+1:ℕ):ℝ))^2
    let μ := (stdGauss (cellSet z.R a.n i)).toReal
    0 ≤ (a.data.w i:ℝ) ∧ (a.data.w i:ℝ) ≤ μ ∧
    μ - (a.data.w i:ℝ) < stageEta p / (8*(max 0 P+1)*a.n) := by
  intro z a i
  have h := (adaptive_entries z k σ hk i).1
  erw [mass_eq z.R (n := z.cells) i] at h
  exact ⟨h.1, h.2.1, h.2.2.trans (accuracy_scale k σ hk hs p).1⟩

private theorem abs_err {x : ℝ} {a : ℚ} {d : ℕ} {y : ℝ}
    (h : Accurate x a d) (hy : 2 / (2:ℝ)^d < y) :
    |(a:ℝ)-x| < y := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.2.1)]
  exact h.2.2.trans hy

theorem effort_transfer (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    let a := adaptiveStage k σ p
    ∀ i j, |(a.data.a i j:ℝ) - aBox k σ (cellMid z.R a.n i) (cellMid z.T a.t j)| < stageEta p/8 := by
  intro z a i j
  have h := ((adaptive_entries z k σ hk i).2 j).1
  erw [mid_cast z.T (n := z.actions) j, mid_cast z.R (n := z.cells) i] at h
  exact abs_err h (accuracy_scale k σ hk hs p).2

theorem noise_transfer (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    let a := adaptiveStage k σ p
    ∀ r j i,
    let t := cellMid z.T a.t j
    |(a.data.h r j i:ℝ) - (t - g_c (BParam σ) (HParam σ)
      (repCode a.m a.l r) (t+cellMid z.R a.n i))^2| < stageEta p/8 := by
  intro z a
  have aux (r : RectIdx z.m z.l) (j : Fin z.actions) (i : Fin z.cells) :
      |((adaptiveData z k σ).h r j i:ℝ) - (cellMid z.T z.actions j - g_c z.B z.H
        (repCode z.m z.l r) (cellMid z.T z.actions j + cellMid z.R z.cells i))^2| <
          stageEta p/8 := by
    rw [← mid_cast z.T j, ← mid_cast z.R i]
    exact abs_err (((adaptive_entries z k σ hk i).2 j).2 r) (accuracy_scale k σ hk hs p).2
  rw [← params_B k σ p, ← params_H k σ p]
  exact aux

end Witsenhausen.Numeric
