module
public import Witsenhausen.RationalIntegration
@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
namespace Witsenhausen

namespace UpperCertificate

namespace RationalIntegration

open Polynomial

/-! The encoder and raw decoder as rational polynomials on each open cell. -/

structure Row where
  lo : ℚ
  hi : ℚ
  center : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ

def data : ℕ → Row
  | 0 => ⟨0, 3.2946246, 1, 5850005, 5848339, -2080, -412, 2⟩
  | 1 => ⟨3.2946246, 9.9636103, 105, 656806624, 11701177, 53132, -2945, -81⟩
  | 2 => ⟨9.9636103, 16.8723171, 213, 1331217637, 11771286, 99687, -2284, -129⟩
  | 3 => ⟨16.8723171, 24.1688412, 326, 2038703116, 12005414, 142475, -1983, -174⟩
  | 4 => ⟨24.1688412, 31.9720151, 447, 2791859569, 12424115, 188925, -2084, -251⟩
  | 5 => ⟨31.9720151, 37, 575, 3595235249, 7596259, 89014, -269, -48⟩
  | _ => ⟨37, 40, 576, 3600000000, 0, 0, 0, 0⟩

noncomputable def Row.branch (R : Row) : Encoder.Branch :=
  ⟨R.lo,R.hi,R.center,R.a,R.b,R.c,R.d,R.e⟩

noncomputable def Row.poly (R : Row) (u : ℚ[X]) : ℚ[X] :=
  let t := (2*u-C R.lo-C R.hi)*C ((R.hi-R.lo)⁻¹)
  (C R.a+C R.b*t+C R.c*(3*t^2-1)*C (1/2)+C R.d*(5*t^3-3*t)*C (1/2)+
    C R.e*(35*t^4-30*t^2+3)*C (1/8))*C (1/10^8)

theorem Row.eval_poly (R : Row) (u : ℚ[X]) (x : ℝ) :
    ev x (R.poly u) = R.branch.value (ev x u) := by
  unfold poly Encoder.Branch.value Encoder.Branch.legendre Encoder.Branch.coordinate branch
  simp only [map_mul,map_add,map_sub,map_ofNat,map_one,map_pow,ev_C,
    Rat.cast_sub,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,
    div_eq_mul_inv,one_mul]

set_option maxHeartbeats 1200000 in
private lemma selected (i : ℕ) (hi : i < 7) (x : ℝ)
    (hx : x ∈ Ioo ((data i).lo:ℝ) (data i).hi) :
    0 < x ∧ x < 40 ∧ Encoder.select x = (data i).branch := by
  obtain ⟨hl,hu⟩ := hx
  interval_cases i <;> norm_num [data] at hl hu <;>
    refine ⟨by linarith,by linarith,?_⟩ <;>
    unfold Encoder.select <;> split_ifs <;>
    first | linarith | norm_num [data,Row.branch,Encoder.branch0,Encoder.branch1,
      Encoder.branch2,Encoder.branch3,Encoder.branch4,Encoder.branch5,Encoder.branch6]

def which (i : ℕ) := if i < 7 then 6-i else i-7

def edge (i : ℕ) := if i < 7 then -(data (6-i)).hi else
  if i < 14 then (data (i-7)).lo else 40

def center (i : ℕ) := if i < 7 then -(data (which i)).center else (data (which i)).center

noncomputable def F (i : ℕ) : ℚ[X] :=
  if i < 7 then -(data (which i)).poly (-X) else (data (which i)).poly X

theorem edge_start : edge 0 = -40 := by norm_num [edge,data]
theorem edge_end : edge 14 = 40 := by norm_num [edge]

theorem edge_le (i : ℕ) (hi : i < 14) : (edge i:ℝ) ≤ edge (i+1) := by
  interval_cases i <;> norm_num [edge,data]

private lemma pos_cell (i : ℕ) (hi : i < 14) (h : 7 ≤ i) :
    edge i = (data (which i)).lo ∧ edge (i+1) = (data (which i)).hi := by
  interval_cases i <;> norm_num [edge,data,which]

private lemma neg_cell (i : ℕ) (hi : i < 7) :
    edge i = -(data (which i)).hi ∧ edge (i+1) = -(data (which i)).lo := by
  interval_cases i <;> norm_num [edge,data,which]

theorem encoder_cell (i : ℕ) (hi : i < 14) (x : ℝ)
    (hx : x ∈ Ioo (edge i:ℝ) (edge (i+1))) :
    Encoder.state x = ev x (F i) ∧ Encoder.center x = center i := by
  have hw : which i < 7 := by unfold which; split <;> omega
  by_cases h : i < 7
  · obtain ⟨ha,hb⟩ := neg_cell i h
    rw [ha,hb,Rat.cast_neg,Rat.cast_neg] at hx
    obtain ⟨hl,hu,he⟩ := selected (which i) hw (-x)
      ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hn : x < 0 := by linarith
    have hb' : |x| ≤ 40 := by rw [abs_of_neg hn]; exact hu.le
    simp only [F,center,ite_eq_left h,map_neg,Row.eval_poly,ev_X,Encoder.state,Encoder.center,
      Encoder.oddExtension,ite_eq_left hb',ite_eq_right hn.ne,ite_eq_right hn.not_gt,he,
      Row.branch,Rat.cast_neg]
    constructor <;> trivial
  · obtain ⟨ha,hb⟩ := pos_cell i hi (by omega)
    rw [ha,hb] at hx
    obtain ⟨hl,hu,he⟩ := selected (which i) hw x hx
    have hb' : |x| ≤ 40 := by rw [abs_of_pos hl]; exact hu.le
    simp only [F,center,ite_eq_right h,Row.eval_poly,ev_X,Encoder.state,Encoder.center,
      Encoder.oddExtension,ite_eq_left hb',ite_eq_right hl.ne',ite_eq_left hl,he,Row.branch]
    constructor <;> trivial

def lower (j : ℤ) := (j:ℚ)/8
def upper (j : ℤ) := ((j:ℚ)+1)/8

theorem bin_edges (j : ℤ) :
    observationBin j = Icc (lower j:ℝ) (upper j) := by
  unfold observationBin binCenter lower upper
  push_cast
  congr 1 <;> ring

theorem bin_ordered (j : ℤ) : (lower j:ℝ) ≤ upper j := by
  unfold lower upper
  push_cast
  linarith

noncomputable def K (q : ℚ) : ℚ[X][X] := C (C q)

noncomputable def cubic (R : Decoder.Row) (Z : ℚ[X][X]) : ℚ[X][X] :=
  (K R.a + K R.b*Z + K R.c*Z^2 + K R.d*Z^3)*K (1/(16*10^42))

noncomputable def G (j : ℤ) : ℚ[X][X] :=
  if 0 ≤ j then cubic (Decoder.row j.toNat) (16*X-K (2*(j:ℚ)+1))
  else -cubic (Decoder.row (-j-1).toNat) (K (2*(j:ℚ)+1)-16*X)

private lemma cubic_eval (R : Decoder.Row) (Z : ℚ[X][X]) (x y : ℝ) :
    ev₂ x y (cubic R Z) = R.eval (ev₂ x y Z) := by
  unfold cubic Decoder.Row.eval K
  simp
  ring

theorem decoder_cell (j : ℤ) (hj : j ∈ binIndex) (x y : ℝ)
    (hy : y ∈ Ioo (lower j:ℝ) (upper j)) :
    Decoder.raw y = ev₂ x y (G j) := by
  obtain ⟨hl,hu⟩ := hy
  unfold lower at hl
  unfold upper at hu
  push_cast at hl hu
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  unfold G
  split
  next h =>
    let z := 16*y-(2*(j:ℝ)+1)
    have hz : |z| < 1 := by unfold z; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have he := Decoder.raw_bin (show j.toNat < 400 by omega) hz
    rw [show (j.toNat:ℝ) = j by exact_mod_cast Int.toNat_of_nonneg h,
      show (2*(j:ℝ)+1+z)/16 = y by unfold z; ring] at he
    rw [he,cubic_eval]
    simp [K,z,map_ofNat]
  next h =>
    let z := 2*(j:ℝ)+1-16*y
    have hz : |z| < 1 := by unfold z; exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have he := Decoder.raw_bin (show (-j-1).toNat < 400 by omega) hz
    have hj' : ((-j-1).toNat:ℝ) = -(j:ℝ)-1 := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -j-1 by omega)
    rw [hj',show (2*(-(j:ℝ)-1)+1+z)/16 = -y by unfold z; ring] at he
    have h₁ : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have h₂ : (-400:ℝ) ≤ j := by exact_mod_cast hj₁
    have hn : y < 0 := by linarith
    have hb : |y| ≤ 50 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hr : Decoder.raw y = -Decoder.raw (-y) := by
      have hp : 0 < -y := by linarith
      simp [Decoder.raw,hb,hn.ne,hn.not_gt,hp.ne',hp]
    rw [hr,he,map_neg,cubic_eval]
    simp [K,z,map_ofNat]

end RationalIntegration
end UpperCertificate
end Witsenhausen

