module
public import Witsenhausen.PackedPowers
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Packed

/-! Integer coefficients of the translated decoder residual. -/

def Q : ℤ := 16*10^42

structure ZRow where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def ZRow.toResidual (R : ZRow) : Residual := ⟨R.a/Q,R.b/Q,R.c/Q,R.d/Q⟩

def ZRow.coeff (R : ZRow) : ℕ → ℕ → ℤ
  | 0,0 => Q^2
  | 1,0 => R.a*Q
  | 1,1 => R.b*Q
  | 1,2 => R.c*Q
  | 1,3 => R.d*Q
  | 2,0 => R.a^2
  | 2,1 => 2*R.a*R.b
  | 2,2 => R.b^2+2*R.a*R.c
  | 2,3 => 2*(R.a*R.d+R.b*R.c)
  | 2,4 => R.c^2+2*R.b*R.d
  | 2,5 => 2*R.c*R.d
  | 2,6 => R.d^2
  | _,_ => 0

theorem ZRow.coeff_eq (R : ZRow) (r k : ℕ) (hr : r ≤ 2) (hk : k ≤ 6) :
    R.toResidual.coeff r k = (R.coeff r k:ℚ)/(Q:ℚ)^2 := by
  interval_cases r <;> interval_cases k <;>
    norm_num [toResidual,coeff,Residual.coeff,Q] <;> ring

def translate (R : Decoder.Row) (c v w s : ℤ) : ZRow :=
  ⟨c*10^42-s*(R.a+R.b*v+R.c*v^2+R.d*v^3),
    -s*w*(R.b+2*R.c*v+3*R.d*v^2),
    -s*w^2*(R.c+3*R.d*v),
    -s*w^3*R.d⟩

theorem translate_eq (R : Decoder.Row) (c v w s : ℤ) :
    (translate R c v w s).toResidual = translateRow R (c/16) v w s := by
  unfold translate ZRow.toResidual translateRow Q
  dsimp only
  congr 1 <;> push_cast <;> ring

def ctr (i : ℕ) := (center i).num

theorem ctr_eq (i : ℕ) (hi : i < 14) :
    (ctr i:ℚ) = center i ∧ |ctr i| ≤ 640 := by
  interval_cases i <;> norm_num [ctr,center,data,which]

def row (i : ℕ) (j : ℤ) :=
  if 0 ≤ j then translate (Decoder.row j.toNat) (ctr i) (ctr i-(2*j+1)) 16 1
  else translate (Decoder.row (-j-1).toNat) (ctr i) (2*j+1-ctr i) (-16) (-1)

theorem row_eq (i : ℕ) (hi : i < 14) (j : ℤ) :
    (row i j).toResidual = residual i j := by
  unfold row residual
  dsimp only
  split <;> rw [translate_eq] <;> push_cast <;> rw [(ctr_eq i hi).1] <;>
    congr 1 <;> ring

def offset (i : ℕ) (j : ℤ) := 2*j+1-ctr i

theorem offset_bound (i : ℕ) (hi : i < 14) (j : ℤ) (hj : j ∈ selectedBins i) :
    |offset i j| ≤ 160 := by
  have h := (Finset.mem_filter.mp hj).2
  rw [← (ctr_eq i hi).1] at h
  unfold offset
  exact_mod_cast h

private def bounded (R : Decoder.Row) :=
  decide (|R.a| ≤ 10^46 ∧ |R.b| ≤ 10^46 ∧ |R.c| ≤ 10^46 ∧ |R.d| ≤ 10^46)

set_option maxRecDepth 4000 in
private theorem checked : Decoder.rows.all bounded = true := by decide +kernel

private theorem row_bound (j : ℕ) (hj : j < 400) : bounded (Decoder.row j) = true := by
  have hj' : j < Decoder.rows.length := by rw [Decoder.row_count]; exact hj
  apply List.all_eq_true.mp checked
  rw [Decoder.row,List.getElem?_eq_getElem hj']
  exact List.getElem_mem hj'

def ZRow.small (R : ZRow) : Prop :=
  |R.a| ≤ 2^200 ∧ |R.b| ≤ 2^200 ∧ |R.c| ≤ 2^200 ∧ |R.d| ≤ 2^200

private theorem translate_small (R : Decoder.Row) (c v w s : ℤ)
    (h : bounded R = true) (hc : |c| ≤ 640) (hv : |v| ≤ 160)
    (hw : |w| ≤ 16) (hs : |s| ≤ 1) :
    (translate R c v w s).small := by
  unfold bounded at h
  obtain ⟨ha,hb,hr,hd⟩ := of_decide_eq_true h
  have mul_abs_bound {a : ℤ} (ha : |a| ≤ 10^46) (hv : |v| ≤ 160) (n : ℕ) :
      |a*v^n| ≤ 10^46*160^n := by rw [abs_mul,abs_pow]; gcongr
  have h₁ := (abs_add_le R.a (R.b*v)).trans
    (add_le_add ha (show |R.b*v| ≤ 10^46*160 by rw [abs_mul]; gcongr))
  have h₂ := (abs_add_le (R.a+R.b*v) (R.c*v^2)).trans
    (add_le_add h₁ (mul_abs_bound hr hv 2))
  have h₃ := (abs_add_le (R.a+R.b*v+R.c*v^2) (R.d*v^3)).trans
    (add_le_add h₂ (mul_abs_bound hd hv 3))
  have h₄ := (abs_add_le R.b (2*R.c*v)).trans
    (add_le_add hb (show |2*R.c*v| ≤ 2*10^46*160 by
      simp only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]; gcongr))
  have h₅ := (abs_add_le (R.b+2*R.c*v) (3*R.d*v^2)).trans
    (add_le_add h₄ (show |3*R.d*v^2| ≤ 3*10^46*160^2 by
      simp only [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<3)]; gcongr))
  have h₆ := (abs_add_le R.c (3*R.d*v)).trans
    (add_le_add hr (show |3*R.d*v| ≤ 3*10^46*160 by
      simp only [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]; gcongr))
  unfold translate ZRow.small
  dsimp only
  refine ⟨(abs_sub _ _).trans ?_,?_,?_,?_⟩ <;>
    simp only [abs_mul,abs_pow,abs_neg,abs_of_pos (by decide : (0:ℤ)<10)]
  · apply le_trans (b := 640*10^42+1*(10^46+10^46*160+10^46*160^2+10^46*160^3))
    · gcongr
    · decide
  · apply le_trans (b := 1*16*(10^46+2*10^46*160+3*10^46*160^2))
    · gcongr
    · decide
  · apply le_trans (b := 1*16^2*(10^46+3*10^46*160))
    · gcongr
    · decide
  · apply le_trans (b := 1*16^3*10^46)
    · gcongr
    · decide

theorem row_small (i : ℕ) (hi : i < 14) (j : ℤ) (hj : j ∈ selectedBins i) :
    (row i j).small := by
  have h := offset_bound i hi j hj
  unfold offset at h
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  unfold row
  split
  · apply translate_small _ _ _ _ _ (row_bound _ (by omega)) (ctr_eq i hi).2 _
      (by decide) (by decide)
    rw [abs_sub_comm]
    exact h
  · exact translate_small _ _ _ _ _ (row_bound _ (by omega)) (ctr_eq i hi).2 h
      (by decide) (by decide)

set_option maxHeartbeats 1500000 in
set_option exponentiation.threshold 1000 in
theorem coeff_bound (R : ZRow) (h : R.small) (r k : ℕ) (hr : r ≤ 2) (hk : k ≤ 6) :
    |R.coeff r k| ≤ 2^420 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hq : |Q| ≤ 2^200 := by decide
  have hp {x y : ℤ} (hx : |x| ≤ 2^200) (hy : |y| ≤ 2^200) :
      |x*y| ≤ 2^400 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (by positivity) (by positivity)).trans (by decide +kernel)
  have hp₂ {x : ℤ} (hx : |x| ≤ 2^400) : |2*x| ≤ 2^401 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg (2:ℤ))).trans (by decide +kernel)
  have he₁ := (abs_add_le _ _).trans (add_le_add (hp hb hb) (hp₂ (hp ha hc)))
  have he₂ := (abs_add_le _ _).trans (add_le_add (hp ha hd) (hp hb hc))
  have he₃ := (abs_add_le _ _).trans (add_le_add (hp hc hc) (hp₂ (hp hb hd)))
  have he₄ := (mul_le_mul_of_nonneg_left he₂ (abs_nonneg (2:ℤ)))
  rw [← abs_mul] at he₄
  interval_cases r <;> interval_cases k <;>
    simp only [ZRow.coeff,pow_two,mul_assoc] <;>
    first
    | decide +kernel
    | exact (hp (by assumption) (by assumption)).trans (by decide +kernel)
    | exact (hp₂ (hp (by assumption) (by assumption))).trans (by decide +kernel)
    | exact he₁.trans (by decide +kernel)
    | exact he₃.trans (by decide +kernel)
    | exact he₄.trans (by decide +kernel)

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Packed
