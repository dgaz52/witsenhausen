module
public import Witsenhausen.ParameterTransfer
@[expose] public section

/-! A name answers every positive rational tolerance with a rational
approximation. The returned table is evaluated at the true source scale. -/
namespace Witsenhausen.Numeric

def Names (f : ℚ → ℚ) (x : ℝ) : Prop := ∀ d : ℚ, 0 < d → |(f d:ℝ)-x| ≤ d

def coarse (f : ℚ → ℚ) := |f 1| + 2

def approxPos (f : ℚ → ℚ) (d : ℚ) := max d (f d)

def accuracy (f g : ℚ → ℚ) (ε : ℚ) :=
  min 1 (ε / (1+2*((1+coarse f)*((coarse g)^2+1)+2*coarse f)))

def solveNamed (f g : ℚ → ℚ) (ε : ℚ) : Answer :=
  let d := accuracy f g ε
  solve (approxPos f d) (approxPos g d) (DyadicRounding.precision d + 1)

theorem coarse_pos (f : ℚ → ℚ) : 0 < coarse f := by unfold coarse; positivity

theorem approxPos_spec {x : ℝ} {f : ℚ → ℚ} (hx : 0 < x) (hf : Names f x)
    {d : ℚ} (hd : 0 < d) (hu : d ≤ 1) :
    0 < approxPos f d ∧ |(approxPos f d:ℝ)-x| ≤ d ∧ x ≤ coarse f ∧
      (approxPos f d:ℝ) ≤ coarse f := by
  refine ⟨lt_of_lt_of_le hd (le_max_left _ _),?_⟩
  have h := abs_le.mp (hf d hd)
  have h1 := (abs_le.mp (hf 1 (by norm_num))).1
  have h2 := le_abs_self ((f 1):ℝ)
  have h3 : (d:ℝ) ≤ 1 := by exact_mod_cast hu
  have h4 : (0:ℝ) < d := by exact_mod_cast hd
  norm_num at h1
  unfold approxPos coarse
  push_cast
  rw [abs_le]
  rcases le_total (d:ℝ) (f d) with hh|hh
  · rw [max_eq_right hh]
    exact ⟨h,by linarith,by linarith [h.2]⟩
  · rw [max_eq_left hh]
    exact ⟨⟨by linarith [h.1],by linarith⟩,by linarith,by linarith⟩

theorem transport_first {σ τ : ℝ} (hs : 0 < σ) (ht : 0 < τ) (a : Answer) :
    transport σ τ (a.first σ) = a.first τ := by
  funext x
  unfold transport Answer.first
  rw [mul_div_cancel_left₀ _ hs.ne']
  have h := mul_div_cancel₀ x ht.ne'
  linear_combination -h

theorem solveNamed_correct {k σ : ℝ} {f g : ℚ → ℚ} {ε : ℚ}
    (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ) (he : 0 < ε) :
    let a := solveNamed f g ε
    |(a.cost:ℝ) - controlMinCost k σ| < ε ∧ controlAdmissible σ (a.first σ) a.second ∧
    controlCost k σ (a.first σ) a.second < controlMinCost k σ + ε := by
  let d := accuracy f g ε
  let p := DyadicRounding.precision d + 1
  have hK := coarse_pos f
  have hS := coarse_pos g
  have hd : 0 < d := by unfold d accuracy; exact lt_min (by norm_num) (by positivity)
  have hu : d ≤ 1 := min_le_left _ _
  have hr : (d:ℝ) ≤ 1 := by exact_mod_cast hu
  have hb : (d:ℝ) * (1+2*modulus (coarse f) (coarse g)) ≤ ε := by
    unfold modulus
    exact_mod_cast (le_div_iff₀ (by positivity : (0:ℚ) <
      1+2*((1+coarse f)*((coarse g)^2+1)+2*coarse f))).mp
      (show d ≤ _ from min_le_right _ _)
  have hd2 : (2:ℝ)^(-(p:ℤ)) < d := by
    rw [zpow_neg,zpow_natCast,← one_div]
    have h := (DyadicRounding.precision_spec hd).1
    have hq := (show (1:ℚ)/2^p < d from lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))) h)
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq
  obtain ⟨hl,hk',hK1,hK2⟩ := approxPos_spec hk hf hd hu
  obtain ⟨ht,hs',hS1,hS2⟩ := approxPos_spec hs hg hd hu
  have hl' : (0:ℝ) < approxPos f d := by exact_mod_cast hl
  have ht' : (0:ℝ) < approxPos g d := by exact_mod_cast ht
  have hfwd := value_transfer hk hl' hs ht' hS1 hK2 (by rwa [abs_sub_comm]) hr (abs_le.mp hk').2
  have hrev := value_transfer hl' hk ht' hs hS2 hK1 hs' hr (by linarith [(abs_le.mp hk').1])
  have hc := solve_correct _ _ hl ht
  have hv := abs_le.mp (hc.1 p (by unfold p; omega))
  obtain ⟨ha,hcst⟩ := hc.2.2.2.1 p (by unfold p; omega)
  have hd3 : (d:ℝ) ≤ approxPos f d := by exact_mod_cast (le_max_left d (f d))
  have htfr := transport_bound hl' hk ht' hs hS2 hK1 hs' hr
    (by linarith [(abs_le.mp hk').1]) ha (hcst.trans (by linarith))
  have had := transport_admissible hs ha
  rw [transport_first ht' hs] at htfr had
  have hnn : 0 ≤ (d:ℝ)*modulus (coarse f) (coarse g) := by unfold modulus; positivity
  dsimp only [solveNamed]
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,had,?_⟩
  · linarith only [hv.1,hrev,hd2,hb,hnn]
  · linarith only [hv.2,hfwd,hd2,hb,hnn]
  · linarith only [htfr,hcst,hfwd,hd2,hb]

end Witsenhausen.Numeric
