module
public import Witsenhausen.GaussianEnclosure
public import Witsenhausen.TripleAssembly

@[expose] public section

/-!
# Rational triple tables

The cell values can be supplied by any rational lower enclosure of the two
Gaussian coefficients. All quadrature factors, guards, prefactors and the
rounding divisor are evaluated exactly in the rationals. Only the assembled
table entry is rounded to an integer number of trillionths.
-/

namespace Witsenhausen.ChainCertificate.Rational

abbrev TripleCell := Box → Box → Box → ℚ → ℚ → ℚ → ℚ

def activeQ (x z : ℚ) : Bool :=
  decide (0 ≤ z ∧ z ≤ 7/4 ∧ ((0 ≤ x ∧ x ≤ 7/4) ∨ (3 ≤ x ∧ x ≤ 9)))

def loQ (x : ℚ) : ℚ := if 2 ≤ x then 0 else -4
def countQ (x : ℚ) : ℕ := if 2 ≤ x then 140 else 160
def squareFactorQ (x : ℚ) := if 2 ≤ x then x^2 else (max 0 (x-1/80))^2
def crossFactorQ (x z : ℚ) :=
  (if 2 ≤ x then (2:ℚ) else 1)*max 0 (x-1/80)*max 0 (z-1/80)
def slopeQ (x z : ℚ) :=
  if 2 ≤ x then max (2*x+z) (21-2*x+z) + 0.06 + 2/(x-1/80) else 16
def divisorQ (x z : ℚ) := 1 + 0.000157 + 0.000027*(slopeQ x z)^2
def curvatureQ (x z : ℚ) := 1+((x+z)^2+x^2)/4

def sumQ (f : ℚ → ℚ) (x z : ℚ) :=
  ∑ i ∈ Finset.range (countQ x),
    (1/20)*f (loQ x+i/20+1/40)*(1-curvatureQ x z*(1/20)^2/24)

def tripleQ (squareQ crossQ : TripleCell) (U A B : Box) (x z : ℚ) :=
  if activeQ x z then
    (squareFactorQ x * sumQ (fun y => squareQ U A B y x z) x z +
      crossFactorQ x z * sumQ (fun y => crossQ U A B y x z) x z) / divisorQ x z
  else 0

def leftQ (squareQ crossQ : TripleCell) (r : ℚ) (i g t : ℕ) : ℕ :=
  ⌊max 0 (tripleQ squareQ crossQ (weights r (i-2)) (weights r (i-1)) (weights r i)
    (t/80) (g/80)) * 10^12⌋₊

def rightQ (squareQ crossQ : TripleCell) (r : ℚ) (i g t : ℕ) : ℕ :=
  ⌊max 0 (tripleQ squareQ crossQ (weights r i) (weights r (i-1)) (weights r (i-2))
    (t/80) (g/80)) * 10^12⌋₊

theorem activeQ_iff (x z : ℚ) : activeQ x z = true ↔ active x z := by
  rw [activeQ,decide_eq_true_eq]
  unfold active
  norm_cast
  rw [show (7:ℝ)/4 = ((7/4:ℚ):ℝ) by norm_num,Rat.cast_le,Rat.cast_le]

private theorem parameters (x z : ℚ) :
    (loQ x:ℝ) = lo x ∧ countQ x = count x ∧
    (squareFactorQ x:ℝ) = squareFactor x ∧ (crossFactorQ x z:ℝ) = crossFactor x z ∧
    (divisorQ x z:ℝ) = tripleDivisor (tableSlope x z) ∧
    (curvatureQ x z:ℝ) = tripleCurvature x z := by
  have he : (2:ℝ) ≤ x ↔ 2 ≤ x := by norm_cast
  unfold loQ lo countQ count squareFactorQ squareFactor crossFactorQ crossFactor
    divisorQ tripleDivisor slopeQ tableSlope largeSlope curvatureQ tripleCurvature
  by_cases hx : 2 ≤ x <;> simp only [he,hx,ite_true,ite_false] <;> push_cast <;> norm_num

theorem sumQ_bound {f : ℚ → ℚ} {F : ℝ → ℝ} (hf : ∀ y : ℚ, (f y:ℝ) ≤ F y)
    {x z : ℚ} (ha : active x z) :
    (sumQ f x z:ℝ) ≤ tripleSum F (tripleCurvature x z) (lo x) (count x) := by
  obtain ⟨hl,hn,_,_,_,hk⟩ := parameters x z
  have hx : (0:ℝ) ≤ x ∧ (x:ℝ) ≤ 9 := by
    rcases ha.2.2 with h|h <;> constructor <;> linarith
  have hz := ha.1
  have hz' := ha.2.1
  have hp : 0 ≤ 1-tripleCurvature x z*(1/20)^2/24 := by
    unfold tripleCurvature
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ (x:ℝ)+z)
      (by linarith : (x:ℝ)+z ≤ 11) 2
    have h2 := pow_le_pow_left₀ hx.1 hx.2 2
    linarith
  unfold sumQ tripleSum
  push_cast
  rw [hn]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hk]
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := hf (loQ x+i/20+1/40)
  push_cast at h
  rw [hl] at h
  exact h

variable (squareQ crossQ : TripleCell)
variable (hs : ∀ {U A B : Box} {u a b : ℝ}, Holds U u → Holds A a → Holds B b →
  0 < b → ∀ y x z : ℚ, (squareQ U A B y x z:ℝ) ≤ squareTerm u a b y x z)
variable (hc : ∀ {U A B : Box} {u a b : ℝ}, Holds U u → Holds A a → Holds B b →
  0 < b → ∀ y x z : ℚ, (crossQ U A B y x z:ℝ) ≤ crossTerm u a b y x z)

include hs hc in
theorem tripleQ_le {U A B : Box} {u a b : ℝ} (hu : Holds U u) (ha : Holds A a)
    (hb : Holds B b) (hb' : 0 < b) (x z : ℚ) :
    (tripleQ squareQ crossQ U A B x z:ℝ) ≤ tripleEntry u a b x z := by
  unfold tripleQ tripleEntry
  by_cases h : active x z
  · rw [ite_eq_left ((activeQ_iff _ _).mpr h),ite_eq_left h]
    obtain ⟨_,_,hs',hc',hd,_⟩ := parameters x z
    push_cast
    rw [hs',hc',hd]
    obtain ⟨h1,h2,h3⟩ := factors_nonnegative x z (tableSlope x z)
    apply div_le_div_of_nonneg_right _ h3.le
    exact add_le_add
      (mul_le_mul_of_nonneg_left (sumQ_bound (fun y => hs hu ha hb hb' y x z) h) h1)
      (mul_le_mul_of_nonneg_left (sumQ_bound (fun y => hc hu ha hb hb' y x z) h) h2)
  · rw [ite_eq_right (mt (activeQ_iff _ _).mp h),ite_eq_right h]
    simp

private theorem floor_lower {p : ℚ} {q : ℝ} (h : (p:ℝ) ≤ q) :
    (⌊max 0 p * 10^12⌋₊ : ℝ) / 10^12 ≤ max 0 q := by
  have h' : (⌊max 0 p * 10^12⌋₊:ℚ) / 10^12 ≤ max 0 p :=
    (div_le_iff₀ (by norm_num : (0:ℚ)<10^12)).mpr (Nat.floor_le (by positivity))
  have he := (Rat.cast_le (K := ℝ)).mpr h'
  push_cast at he
  exact he.trans (max_le_max le_rfl h)

include hs hc in
theorem tripleQ_bound (r : ℚ) (T : DP.Tables) :
    TripleEntries r {T with left := leftQ squareQ crossQ r, right := rightQ squareQ crossQ r} := by
  intro i _ _ g _ t _
  have hw (j) : 0 < weight r j := Real.exp_pos _
  have he (j k l : ℕ) := floor_lower (tripleQ_le squareQ crossQ hs hc
    (weights_spec r j) (weights_spec r k) (weights_spec r l) (hw l) (t/80) (g/80))
  simp only [leftQ,rightQ,leftValue,rightValue,Nat.add_sub_cancel,
    show i+1-2=i-1 by omega]
  constructor
  · simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using he (i-1) i (i+1)
  · simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using he (i+1) i (i-1)

end Witsenhausen.ChainCertificate.Rational
