module
public import Witsenhausen.GaussianEnclosure
@[expose] public section

open MeasureTheory ProbabilityTheory Real
namespace Witsenhausen.ChainCertificate.Rational

def digits (d : ℕ) (q : ℚ) := ⌊q*10^d⌋₊
def down (q : ℚ) : ℚ := (digits 40 q:ℚ)/10^40

theorem digits_le (d : ℕ) {q : ℚ} {y : ℝ} (hy : 0 ≤ y) (h : (q:ℝ) ≤ y) :
    (digits d q:ℝ)/10^d ≤ y := by
  rw [div_le_iff₀ (by positivity)]
  have ht : (q:ℝ)*10^d ≤ y*10^d := mul_le_mul_of_nonneg_right h (by positivity)
  have hr : ((q*10^d:ℚ):ℝ) ≤ y*10^d := by push_cast; exact ht
  unfold digits
  by_cases hn : 0 ≤ q*10^d
  · have h1 := (Rat.cast_le (K := ℝ)).mpr (Nat.floor_le hn)
    simpa only [Rat.cast_natCast] using h1.trans hr
  · rw [Nat.floor_of_nonpos (le_of_not_ge hn),Nat.cast_zero]
    positivity

theorem down_le {q : ℚ} {y : ℝ} (hy : 0 ≤ y) (h : (q:ℝ) ≤ y) : (down q:ℝ) ≤ y := by
  unfold down
  push_cast
  exact digits_le 40 hy h

theorem down_pos (q : ℚ) : 0 ≤ (down q:ℝ) := by unfold down; positivity

def effortQ (r : ℚ) (i : ℕ) (a : DP.Symbol) :=
  digits 12 ((weights r i).lo *
    (if a = 721 then (360*(1/80))^2/25 else (1/80*((a.val:ℚ)-360))^2/25))

theorem effortQ_bound (r : ℚ) (T : DP.Tables) : EffortBound r {T with effort := effortQ r} := by
  intro i _ a
  have h0 : 0 ≤ symbolEffort (1/80) a := by unfold symbolEffort; split <;> positivity
  apply digits_le 12 (mul_nonneg (weights_spec r i).nonneg h0)
  have hb := mul_le_mul_of_nonneg_right (weights_spec r i).2.1 h0
  unfold symbolEffort at hb ⊢
  split <;> push_cast <;> split_ifs at hb <;> first | contradiction | exact hb

def localMass (A : Box) (v : ℚ) := times A (normal v)

theorem local_spec {A : Box} {a : ℝ} (ha : Holds A a) (v : ℚ) :
    Holds (localMass A v) (a*gaussianPDFReal 0 1 v) := ha.mul (normal_spec v)

def ratio (A B C : Box) := (times A C).lo / (plus (plus A B) C).hi

theorem ratio_le {A B C : Box} {a b c : ℝ} (ha : Holds A a) (hb : Holds B b)
    (hc : Holds C c) (hp : 0 < c) : (ratio A B C:ℝ) ≤ coeff a b c :=
  (ha.mul hc).div ((ha.add hb).add hc) (add_pos_of_nonneg_of_pos (add_nonneg ha.nonneg hb.nonneg) hp)

def binaryQCell (A B : Box) (t y : ℚ) :=
  down (1/80 * (ratio (localMass A y) ⟨0,0⟩ (localMass B (y-t)) * t^2) *
    (1-(1+t^2/4)*(1/80)^2/24))

theorem binaryQCell_le {A B : Box} {a b : ℝ} (ha : Holds A a) (hb : Holds B b)
    (hp : 0 < b) (t y : ℚ) (ht : 0 ≤ t) (hu : t ≤ 12) :
    (binaryQCell A B t y:ℝ) ≤ 1/80 * binaryDensity a b t y * (1-(1+(t:ℝ)^2/4)*(1/80)^2/24) := by
  have h1 := local_spec ha y
  have h2 := local_spec hb (y-t)
  have h3 := ratio_le h1 (show Holds ⟨0,0⟩ 0 by simp [Holds]) h2
    (mul_pos hp (gaussianPDFReal_pos _ _ _ one_ne_zero))
  have h4 : 0 ≤ 1-(1+(t:ℝ)^2/4)*(1/80)^2/24 := by
    nlinarith [pow_le_pow_left₀ ((Rat.cast_nonneg (K := ℝ)).mpr ht)
      (by exact_mod_cast hu : (t:ℝ) ≤ 12) 2]
  have hn := h1.nonneg
  have hm := h2.nonneg
  push_cast at h3 hm
  unfold binaryDensity binaryQCell
  apply down_le
  · unfold coeff; positivity
  · push_cast
    gcongr

def binaryQ (r : ℚ) (i j : ℕ) :=
  let t := (j:ℚ)/80
  digits 12 (∑ n ∈ Finset.range 960, binaryQCell (weights r (i-1)) (weights r i) t
    (t/2-6+n*(1/80)+1/80/2))

theorem binaryQ_bound (r : ℚ) (T : DP.Tables) : BinaryBound r {T with binary := binaryQ r} := by
  intro i _ j hj
  apply digits_le 12 (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  unfold binaryTable binarySum
  rw [Rat.cast_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have h := binaryQCell_le (weights_spec r i) (weights_spec r (i+1)) (exp_pos _)
    (j/80) (j/80/2-6+n*(1/80)+1/80/2) (by positivity)
    (by linarith [show (j:ℚ) ≤ 923 by exact_mod_cast hj])
  push_cast at h
  exact h

end Witsenhausen.ChainCertificate.Rational
