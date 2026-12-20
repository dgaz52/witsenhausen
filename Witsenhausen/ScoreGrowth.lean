module

public import Witsenhausen.ScoreBits
public import Witsenhausen.EntryTransfer
public import Witsenhausen.MeshGrowth

@[expose] public section


namespace Witsenhausen.Numeric.ScoreBits

private theorem tag_bound {d : ℕ} {x : ℚ} {y : ℝ} (h : Accurate y x d)
    (hy : y ≤ 2^d) : tag d x ≤ 2^(2*d) := by
  have hx : x ≤ 2^d := by exact_mod_cast h.2.1.trans hy
  have hval : x * 2^d ≤ ((2^(2*d):ℕ):ℚ) := by
    push_cast
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  exact (Nat.floor_mono hval).trans (Nat.floor_natCast _).le

private theorem mid_bound (L : ℕ) {n : ℕ} (i : Fin n) : |(mid L i:ℝ)| ≤ L := by
  rw [mid_cast]
  exact abs_le.mpr (cellMid_mem_Icc (Nat.cast_nonneg L) n i)

private theorem depth_bounds (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    (k:ℝ)*((z.T:ℝ)+(σ:ℝ)*z.R)^2+(z.W:ℝ)^2 ≤ 2^z.d ∧ z.cells ≤ 2^z.d := by
  let z := params k σ p
  have hR : 2 ≤ z.R := (radius_transfer k σ hk hs p).1
  have hn : 0 < z.nu := by
    change 0 < 2*z.R*2^(meshDepth k σ p z.H z.R z.T z.S z.W z.m)
    positivity
  have hc : z.cells = z.nu := max_eq_right hn
  let Q := k*(z.T+σ*z.R)^2+(z.W:ℚ)^2
  have h : 128*(z.nu:ℚ)*(Q+1)/tolerance p < 2^z.d := (depth_spec _ _).mp le_rfl
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hη : tolerance p ≤ 1 := by
    unfold tolerance
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n := p)]
  rw [div_lt_iff₀ (by unfold tolerance; positivity)] at h
  have h' := h.trans_le (mul_le_of_le_one_right (by positivity) hη)
  have hn' : 1 ≤ (z.nu:ℚ) := by exact_mod_cast hn
  have h1 : Q ≤ 2^z.d := by nlinarith
  have h2 : (z.nu:ℚ) ≤ 2^z.d := by nlinarith
  unfold Q at h1
  refine ⟨?_, hc.le.trans ?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem entry_cap (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    EntryCap z k σ (2^(2*z.d)) := by
  intro z
  have hP := (depth_bounds k σ hk hs p).1
  have hs' : 0 ≤ (σ:ℝ) := by positivity
  constructor
  · intro i
    apply tag_bound (adaptive_entries z k σ hk i).1
    apply le_trans _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    unfold MeasureTheory.Measure.real
    apply le_trans _ (show (stdGauss Set.univ).toReal ≤ 1 by simp)
    exact ENNReal.toReal_mono (by simp) (MeasureTheory.measure_mono (Set.subset_univ _))
  · intro i j
    apply tag_bound ((adaptive_entries z k σ hk i).2 j).1
    apply le_trans _ hP
    apply le_trans _ (le_add_of_nonneg_right (sq_nonneg _))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply le_trans (abs_sub _ _)
    rw [abs_mul, abs_of_nonneg hs']
    exact add_le_add (mid_bound _ _) (mul_le_mul_of_nonneg_left (mid_bound _ _) hs')
  · intro r j i
    apply tag_bound (((adaptive_entries z k σ hk i).2 j).2 r)
    apply le_trans _ hP
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    let t := (mid z.T j:ℝ)
    let v := (mid z.R i:ℝ)
    have hg : |g_c z.B z.H (repCode z.m z.l r) (t+v)| ≤ 2*|t+v|+z.B :=
      abs_clippedDecoder_le (Nat.cast_nonneg _) _ _ _ _
    have hw : z.W = 3*z.T+2*z.R+z.B+1 := rfl
    rw [hw]
    push_cast
    apply le_trans (abs_sub _ _)
    apply le_trans (add_le_add (mid_bound z.T j) hg)
    have htv := (abs_add_le t v).trans (add_le_add (mid_bound z.T j) (mid_bound z.R i))
    linarith

theorem score_growth (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p : ℕ,
    let z := params k σ p
    let limit := 2^(C*(p+1))
    (∀ r i j, rowTag z k σ r i j ≤ limit) ∧
    (∀ r, scoreTag z k σ r ≤ limit) ∧
    valueTag z k σ ≤ limit := by
  obtain ⟨E,hE⟩ := mesh_growth k σ hk hs
  refine ⟨10*E+1, fun p => ?_⟩
  let z := params k σ p
  have hd : z.d ≤ E*(p+1) := (hE p).2.2
  have hcap := entry_cap k σ hk hs p
  have he : z.d ≤ 2*z.d := by omega
  have hn := (depth_bounds k σ hk hs p).2.trans
    (Nat.pow_le_pow_right (by decide) he)
  obtain ⟨hr,hv⟩ := cap_bits z (M := 2^(2*z.d)) (2*z.d) he hn le_rfl
  have h₁ : 3*(2*z.d)+1 ≤ (10*E+1)*(p+1) := by nlinarith
  have h₂ : 5*(2*z.d)+1 ≤ (10*E+1)*(p+1) := by nlinarith
  have hu := hv.trans (Nat.pow_le_pow_right (by decide) h₂)
  exact ⟨fun r i j => (row_bound z k σ hcap r i j).trans
    (hr.trans (Nat.pow_le_pow_right (by decide) h₁)),
    fun r => (score_bound z k σ hcap r).trans hu, (value_bound z k σ hcap).trans hu⟩

end Witsenhausen.Numeric.ScoreBits
