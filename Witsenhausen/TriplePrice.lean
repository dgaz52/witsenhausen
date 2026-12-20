module
public import Witsenhausen.PackedTriple
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch.Tri

def d (t : ℕ) := if 160 ≤ t then 400*(t-1) else 1
def w (g t : ℕ) := if 160 ≤ t then
    (5*max (2*t+g) (1680-2*t+g)+24)*(t-1)+64000 else 16
def cur (g t : ℕ) := 245760000-25600-(t+g)^2-t^2
def numerator (g t v : ℕ) := v * cur g t * d t ^ 2
def denominator (g t : ℕ) := 245760000 * 128000 * (1000157 * d t ^ 2 + 27*w g t ^ 2)
def price (g t v : ℕ) := numerator g t v / denominator g t

theorem d_pos (t : ℕ) : 0 < d t := by unfold d; split <;> omega

theorem diff (t : ℕ) : ((t-1:ℕ):ℚ) = max 0 ((t:ℚ)/80-1/80)*80 := by
  by_cases h : t = 0
  · subst t; norm_num
  have : (1:ℚ) ≤ (t:ℚ) := by exact_mod_cast (show 1 ≤ t by omega)
  rw [Nat.cast_sub (by omega),max_eq_right (by linarith)]
  push_cast; ring

theorem sq_eq (t : ℕ) : squareFactorQ ((t:ℚ)/80) = (sq t:ℚ)/6400 := by
  have hh : 2 ≤ (t:ℚ)/80 ↔ 160 ≤ t := by rw [le_div_iff₀ (by norm_num)];norm_num
  simp only [squareFactorQ,sq,hh]
  split <;> push_cast <;> try rw [diff]
  all_goals ring

theorem cr_eq (g t : ℕ) : crossFactorQ ((t:ℚ)/80) ((g:ℚ)/80) = (cr g t:ℚ)/6400 := by
  have hh : 2 ≤ (t:ℚ)/80 ↔ 160 ≤ t := by rw [le_div_iff₀ (by norm_num)];norm_num
  simp only [crossFactorQ,cr,hh,Nat.cast_mul,diff]
  split <;> norm_num <;> ring

theorem slope_eq {t : ℕ} (ht : t ≤ 640) (g : ℕ) :
    slopeQ ((t:ℚ)/80) ((g:ℚ)/80) = (w g t:ℚ) / (d t:ℚ) := by
  have hh : 2 ≤ (t:ℚ)/80 ↔ 160 ≤ t := by rw [le_div_iff₀ (by norm_num)];norm_num
  simp only [slopeQ,d,w,hh]
  split
  · rename_i h
    have ht' : (160:ℚ) ≤ t := by exact_mod_cast h
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_max,
        Nat.cast_add,Nat.cast_add,Nat.cast_mul (m:=400),Nat.cast_sub (by omega : 2*t ≤ 1680),Nat.cast_sub (by omega : 1 ≤ t)]
    push_cast
    have hm : max (2*((t:ℚ)/80)+g/80) (21-2*(t/80)+g/80) =
        max (2*t+g:ℚ) (1680-2*t+g) /80 := by
      rw [← max_div_div_right (by norm_num : (0:ℚ) ≤ 80)]
      congr 1 <;> ring
    rw [hm]
    have h1 : (t:ℚ)/80-1/80 ≠ 0 := by linarith
    have h2 : (t:ℚ)-1 ≠ 0 := by linarith
    field_simp; ring
  · norm_num

theorem cur_eq {t g : ℕ} (ht : t ≤ 640) (hg : g ≤ 27) :
    1-curvatureQ ((t:ℚ)/80) ((g:ℚ)/80)*(1/20)^2/24 = (cur g t:ℚ)/245760000 := by
  have h1 := Nat.pow_le_pow_left ht 2
  have h2 := Nat.pow_le_pow_left (show t+g ≤ 667 by omega) 2
  unfold cur curvatureQ
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring


theorem price_eq {g t : ℕ} (hg : g ≤ 27) (ht : t ≤ 640) (a b : ℕ) :
    (numerator g t (sq t*a+cr g t*b):ℚ) / denominator g t =
    (squareFactorQ ((t:ℚ)/80) * scaleSum (t/80) (g/80) (a*B) +
     crossFactorQ (t/80) (g/80) * scaleSum (t/80) (g/80) (b*B)) /
        divisorQ (t/80) (g/80) * 10^12 := by
  have hd : (0:ℚ) < d t := by exact_mod_cast d_pos t
  unfold scaleSum divisorQ numerator denominator B
  rw [sq_eq,cr_eq,cur_eq ht hg,slope_eq ht]
  push_cast
  field_simp
  ring


noncomputable def take (k u a b g t start count : ℕ) :=
  price g t (weighted (fastMass k u) (fastMass k a) (fastMass k b) g t start count)

theorem take_le {k u a b g t : ℕ} (hk : k ≤ 40) (hu : u < 19) (ha : a < 19)
    (hb : b < 19) (hg : g ≤ 27) (ht : Span t) (start count : ℕ) (hend : start+count ≤ length t) :
    take k u a b g t start count ≤ triple18 (mass18 k) u a b g t := by
  let p := sum18 (mass18 k) u a b g t
  have ht' : t ≤ 640 := by unfold Span at ht; omega
  have act : activeQ ((t:ℚ)/80) (g/80) = true := by
    have hg' : (g:ℚ) ≤ 27 := by exact_mod_cast hg
    have h : (t:ℚ) ≤ 27 ∨ 400 ≤ (t:ℚ) ∧ (t:ℚ) ≤ 640 := by unfold Span at ht; exact_mod_cast ht
    have : (0:ℚ) ≤ g := by positivity
    have : (0:ℚ) ≤ t := by positivity
    unfold activeQ
    apply decide_eq_true
    rcases h with h|⟨h1,h2⟩
    · exact ⟨by positivity,by linarith,Or.inl ⟨by positivity,by linarith⟩⟩
    · exact ⟨by positivity,by linarith,Or.inr ⟨by linarith,by linarith⟩⟩
  have h := sum_le hk hu ha hb hg ht start count hend
  apply le_trans (b := price g t (sq t*p.1 + cr g t*p.2))
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))
  simp only [price,triple18,act,ite_true]
  rw [← Nat.floor_div_eq_div (K:=ℚ),price_eq hg ht']
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num))

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch.Tri
