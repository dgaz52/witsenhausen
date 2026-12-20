module
public import Witsenhausen.RowDistance
@[expose] public section

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named

def capQ (S m C R h : ℚ) :=
  let A := 2*(S*R+h)+C
  2*A*(4*A*h/m+4*h)+(24*S^2+4*C^2)/(1+R^2/4)

theorem cap_cast (S m C R h : ℚ) : (capQ S m C R h:ℝ) = errorCap S m C R h := by
  simp [capQ,errorCap]

theorem small_cap (S m C : ℚ) (hm : 0 < m) {ε : ℚ} (he : 0 < ε) :
    ∃ R h : ℕ, 8*capQ S m C R (tol h) < ε/2 := by
  have hm' := (Rat.cast_pos (K := ℝ)).mpr hm
  have he' := (Rat.cast_pos (K := ℝ)).mpr he
  have htop : Tendsto (fun n : ℕ => 1+(n:ℝ)^2/4) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)^2/4) (fun n => by linarith)
    exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have h0 : Tendsto (fun n : ℕ => 8*errorCap S m C n 0) atTop (𝓝 0) := by
    simpa [errorCap] using ((tendsto_const_nhds (x := 24*(S:ℝ)^2+4*(C:ℝ)^2)).div_atTop htop).const_mul 8
  obtain ⟨R,hR⟩ := (h0.eventually (gt_mem_nhds (show (0:ℝ) < (ε:ℝ)/2 by positivity))).exists
  have hc : Continuous (fun t : ℝ => 8*errorCap S m C R t) := by
    unfold errorCap
    fun_prop (disch := positivity)
  obtain ⟨h,hh⟩ := (((hc.tendsto 0).comp tol_limit).eventually (gt_mem_nhds hR)).exists
  refine ⟨R,h,(Rat.cast_lt (K := ℝ)).mp ?_⟩
  rw [Rat.cast_mul,cap_cast]
  push_cast
  exact hh

theorem coarse_bound {x : ℝ} {f : ℚ → ℚ} (hf : Names f x) : x+1 ≤ coarse f := by
  have h := (abs_le.mp (hf 1 (by norm_num))).1
  unfold coarse
  push_cast at *
  linarith [le_abs_self (f 1:ℝ)]

theorem tol_pos (i : ℕ) : 0 < tol i := by unfold tol; positivity

theorem axis_precision {x : ℝ} {a : ℚ → ℚ} (ha : Names a x)
    (f g : ℚ → ℚ) (j : ℕ) : (axis f g a j:ℝ) - x ≤ tol j := by
  have hK := coarse_pos f
  have hS := coarse_pos g
  let d := accuracy f g (tol j)
  have hd : 0 < d := by unfold d accuracy tol; exact lt_min (by norm_num) (by positivity)
  have h1 : d ≤ tol j := by
    unfold d accuracy
    apply le_trans (min_le_right _ _)
    exact div_le_self (tol_pos j).le (le_add_of_nonneg_right (by positivity))
  have he := (abs_le.mp (ha (d/2) (by positivity))).2
  change (upper a d:ℝ) - x ≤ _
  unfold upper
  push_cast at he ⊢
  linarith [(Rat.cast_le (K := ℝ)).mpr h1]

def safe (m S C R h d : ℚ) :=
  decide (d*(2*(S*R+h)+C+S*R) < m*(h-d*R))

theorem safe_eventual {m : ℚ} (hm : 0 < m) (S C R : ℚ) (h : ℕ) :
    ∀ᶠ j in atTop, safe m S C R (tol h) (tol j) = true := by
  have h1 := tol_limit.mul_const (2*((S:ℝ)*R+tol h)+C+S*R)
  have h2 := (tendsto_const_nhds (x := (tol h:ℝ))).sub (tol_limit.mul_const (R:ℝ))
  have hm' := (Rat.cast_pos (K := ℝ)).mpr hm
  have hp := (Rat.cast_pos (K := ℝ)).mpr (tol_pos h)
  filter_upwards [h1.eventually_lt (h2.const_mul (m:ℝ)) (by simp; positivity)] with j hj
  unfold safe
  apply decide_eq_true
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact hj

end Witsenhausen.Numeric.Named
