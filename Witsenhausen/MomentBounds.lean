module
public import Witsenhausen.EffortCheck
@[expose] public section

open MeasureTheory Polynomial Set
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense

/-! Geometric bounds on the separated moments. -/

private def rowOK (R : Decoder.Row) : Bool :=
  decide (R.a.natAbs + R.b.natAbs + R.c.natAbs + R.d.natAbs ≤ 100 * (16*10^42))

set_option maxRecDepth 4000 in
private theorem checked_rows : Decoder.rows.all rowOK = true := by decide +kernel

theorem decoder_budget : Decoder.budget ≤ 40000 := by
  have he (i : ℕ) (hi : i ∈ Finset.range 400) : (Decoder.row i).major ≤ 100 := by
    have hi' : i < Decoder.rows.length := by rw [Decoder.row_count]; exact Finset.mem_range.mp hi
    have hm : Decoder.row i ∈ Decoder.rows := by
      rw [Decoder.row,List.getElem?_eq_getElem hi']
      exact List.getElem_mem hi'
    have h := List.all_eq_true.mp checked_rows _ hm
    unfold rowOK at h
    rw [decide_eq_true_eq] at h
    rw [Decoder.Row.major,div_le_iff₀ (by norm_num : (0:ℝ) < 16*10^42)]
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    norm_num [Nat.cast_natAbs] at h' ⊢
    exact h'
  exact (Finset.sum_le_sum he).trans (by norm_num)

private theorem int_le {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, |f x| ≤ M) :
    |∫ x in a..b, f x| ≤ M*(b-a) := by
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo,← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const (C := M) measure_Ioo_lt_top
    (fun x hx => by rw [Real.norm_eq_abs]; exact h x hx)).trans
  simp [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem limits (i : ℕ) (hi : i < 14) :
    -40 ≤ (edge i:ℝ) ∧ (edge (i+1):ℝ) ≤ 40 ∧ |(shift i:ℝ)| ≤ 40 := by
  interval_cases i <;> norm_num [edge,data,shift,center,which]

private theorem source_bound {x : ℝ} (hx : |x| ≤ 40) : |ev x sourcePoly| ≤ 1 := by
  rw [sourcePoly_eval,abs_of_nonneg (div_nonneg (density_major_nonneg _) (by norm_num))]
  have ht := truncation_error (v := x/5) (by rw [abs_div]; norm_num; linarith)
  have he : Real.exp (-((x/5)^2/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x/5)])
  unfold normalMajor
  linarith

theorem encoder_bound (i l : ℕ) (hi : i < 14) :
    |(encoderMoment i l:ℝ)| ≤ 80*(3/16:ℝ)^l := by
  obtain ⟨hl,hu,_⟩ := limits i hi
  rw [encoderMoment,interval_eq]
  refine (int_le (M := (3/16:ℝ)^l) (edge_le i hi) ?_).trans ?_
  · intro x hx
    obtain ⟨hf,hc⟩ := encoder_cell i hi x hx
    have h := (Encoder.state_bounds x).2
    rw [hf,hc] at h
    have ht : |x| ≤ 40 := abs_le.mpr ⟨hl.trans hx.1.le,hx.2.le.trans hu⟩
    rw [map_mul,map_pow,map_sub,ev_C,abs_mul,abs_pow]
    apply (mul_le_of_le_one_left (by positivity) (source_bound ht)).trans
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [shift,Rat.cast_div,Rat.cast_ofNat] using h
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem bin_bound (i r m : ℕ) (hi : i < 14) (j : ℤ) (hj : j ∈ selectedBins i) :
    |(binMoment i j r m:ℝ)| ≤ (10.1:ℝ)^m * 41000^r * (1/8) := by
  obtain ⟨hj',hmatch⟩ := Finset.mem_filter.mp hj
  have hc := (Rat.cast_le (K := ℝ)).mpr hmatch
  push_cast at hc
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  rw [binMoment,interval_eq]
  refine (int_le (M := (10.1:ℝ)^m * 41000^r) (bin_ordered j) ?_).trans ?_
  · intro y hy
    have hg := decoder_cell j hj' 0 y hy
    rw [decoderPoly_eval] at hg
    have hv : |y-(shift i:ℝ)| ≤ 10.1 := by
      unfold lower upper at hy
      unfold shift
      push_cast at hy ⊢
      exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hw : |(shift i:ℝ)-ev y (decoderPoly j)| ≤ 41000 := by
      rw [← hg]
      have hb := (Decoder.raw_bound y).trans decoder_budget
      exact (abs_sub _ _).trans (by linarith [(limits i hi).2.2,hb])
    rw [map_mul,map_pow,map_pow,map_sub,map_sub,ev_X,ev_C,abs_mul,abs_pow,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv _)
      (pow_le_pow_left₀ (abs_nonneg _) hw _) (by positivity) (by positivity)
  · unfold lower upper
    push_cast
    apply le_of_eq
    ring

theorem decoder_bound (i r m : ℕ) (hi : i < 14) :
    |(decoderMoment i r m:ℝ)| ≤ 100 * (10.1:ℝ)^m * 41000^r := by
  rw [decoderMoment,Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (bin_bound i r m hi)).trans
  have hc : (selectedBins i).card ≤ 800 :=
    (Finset.card_filter_le _ _).trans_eq bin_count
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (show ((selectedBins i).card:ℝ) ≤ 800 by exact_mod_cast hc) (by positivity)).trans_eq ?_
  ring

end Witsenhausen.UpperCertificate.RationalIntegration.Dense
