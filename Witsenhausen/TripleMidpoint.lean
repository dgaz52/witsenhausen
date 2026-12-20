module
public import Witsenhausen.BinaryMidpoint
public import Witsenhausen.TripleTilt

@[expose] public section

/-!
# Triple midpoint quadrature

For a Gaussian mixture whose centers lie in an interval of radius R,
reweight the two opposite offsets by reciprocal exponentials centered
at that interval's midpoint. The arithmetic mean after reweighting is
bounded using cosh, giving the required product estimate for the mixture.
-/

open MeasureTheory ProbabilityTheory Real Filter
namespace Witsenhausen.ChainCertificate
noncomputable section

private def G (a d y : ℝ) := a * gaussianPDFReal 0 1 (y-d)

private theorem shiftG (a d y x : ℝ) :
    G a d (y+x) = G a d y * exp ((d-y)*x-x^2/2) := by
  simp only [G,gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_assoc,mul_assoc,← exp_add]
  congr 3
  ring

private theorem prodG (a d y x : ℝ) :
    G a d (y+x)*G a d (y-x) = G a d y ^ 2 * exp (-x^2) := by
  rw [sub_eq_add_neg y x,shiftG,shiftG,mul_mul_mul_comm,← exp_add,
    show (d-y)*x-x^2/2+((d-y)* -x-(-x)^2/2) = -x^2 by ring,sq (G a d y)]

private theorem weighted (a d y x c R : ℝ) (ha : 0 ≤ a) (hd : |d-c| ≤ R) :
    G a d (y+x)*exp ((y-c)*x) + G a d (y-x)*exp (-((y-c)*x)) ≤
      2 * G a d y * exp ((-x^2+(R*x)^2)/2) := by
  have hg : 0 ≤ G a d y := mul_nonneg ha (gaussianPDFReal_nonneg _ _ _)
  have h : cosh ((d-c)*x) ≤ exp ((R*x)^2/2) := by
    apply (cosh_le_exp_half_sq _).trans
    rw [exp_le_exp,mul_pow,mul_pow]
    have h' : (d-c)^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
    linarith [mul_le_mul_of_nonneg_right h' (sq_nonneg x)]
  rw [sub_eq_add_neg y x,shiftG,shiftG,mul_assoc,mul_assoc (G a d y),← exp_add,← exp_add]
  rw [show (d-y)*x-x^2/2+(y-c)*x = -x^2/2 + (d-c)*x by ring,
      show (d-y)* -x-(-x)^2/2+ -((y-c)*x) = -x^2/2 + -((d-c)*x) by ring,
      add_div,exp_add,exp_add,exp_add]
  rw [cosh_eq] at h
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hg (exp_pos (-x^2/2)).le)]

private theorem mix_prod {u a b d e c R : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : |d-c| ≤ R) (he : |e-c| ≤ R) (hc : |0-c| ≤ R) (y x : ℝ) :
    let M := fun z => G u d z + G a 0 z + G b e z
    M (y+x)*M (y-x) ≤ M y ^ 2 * exp (-x^2+(R*x)^2) := by
  intro M
  let X := M (y+x)*exp ((y-c)*x)
  let Y := M (y-x)*exp (-((y-c)*x))
  let V := M y * exp ((-x^2+(R*x)^2)/2)
  have h : X + Y ≤ 2*V := by
    unfold X Y V M
    linarith only [weighted u d y x c R hu hd,weighted a 0 y x c R ha hc,weighted b e y x c R hb he]
  have hp (z : ℝ) : 0 ≤ M z := by
    unfold M
    exact add_nonneg (add_nonneg (mul_nonneg hu (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg ha (gaussianPDFReal_nonneg _ _ _))) (mul_nonneg hb (gaussianPDFReal_nonneg _ _ _))
  have h0 : 0 ≤ X+Y :=
    add_nonneg (mul_nonneg (hp _) (exp_pos _).le) (mul_nonneg (hp _) (exp_pos _).le)
  have hl : X*Y ≤ V^2 := by nlinarith [sq_nonneg (X-Y),pow_le_pow_left₀ h0 h 2]
  unfold X Y V at hl
  rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,mul_one,mul_pow,sq (exp _),
    ← exp_add,add_halves] at hl
  exact hl

private theorem pair_from_product {p q m K x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (h : m^2 * exp (-K*x^2) ≤ p*q) :
    2*m*(1-K*x^2/2) ≤ p+q := by
  have he : (m*exp (-K*x^2/2))^2 ≤ p*q := by
    rw [mul_pow,sq (exp _),← exp_add,add_halves]
    exact h
  have ha : 2*(m*exp (-K*x^2/2)) ≤ p+q := by
    have hn : 0 ≤ m*exp (-K*x^2/2) := by positivity
    nlinarith [sq_nonneg (p-q)]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-K*x^2/2)) hm]

private theorem quotient_prod {A B C P Q D K L x : ℝ}
    (hp : 0 < P) (hq : 0 < Q) (hd : 0 < D)
    (hn : C^2*exp (-K*x^2) ≤ A*B)
    (hm : P*Q ≤ D^2*exp (-x^2+(L*x)^2)) :
    (C/D)^2 * exp (-(K-1+L^2)*x^2) ≤ A/P*(B/Q) := by
  rw [div_pow,div_mul_eq_mul_div,← mul_div_mul_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ C^2*exp (-(K-1+L^2)*x^2) * (D^2*exp (-x^2+(L*x)^2)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = C^2*exp (-K*x^2)*D^2 := by
      rw [mul_mul_mul_comm,← exp_add,show -(K-1+L^2)*x^2+(-x^2+(L*x)^2) = -K*x^2 by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg _)

def tripleCurvature (t g : ℝ) := 1+((t+g)^2+t^2)/4

theorem triple_pair {u a b t g : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (y x : ℝ) :
    (2*crossTerm u a b y t g*(1-tripleCurvature t g*x^2/2) ≤
      crossTerm u a b (y+x) t g + crossTerm u a b (y-x) t g) ∧
    (2*squareTerm u a b y t g*(1-tripleCurvature t g*x^2/2) ≤
      squareTerm u a b (y+x) t g + squareTerm u a b (y-x) t g) := by
  let U := G u (-g)
  let A := G a 0
  let B := G b t
  let D := fun z => U z + A z + B z
  let H := fun z => A z + B z
  have hU (z) : 0 ≤ U z := mul_nonneg hu (gaussianPDFReal_nonneg _ _ _)
  have hA (z) : 0 < A z := mul_pos ha (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hB (z) : 0 < B z := mul_pos hb (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hD (z) : 0 < D z := add_pos (add_pos_of_nonneg_of_pos (hU z) (hA z)) (hB z)
  have hH (z) : 0 < H z := add_pos (hA z) (hB z)
  have hd : D (y+x)*D (y-x) ≤ D y ^ 2 * exp (-x^2+((t+g)/2*x)^2) :=
    mix_prod (d := -g) (e := t) (c := (t-g)/2) hu ha.le hb.le
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le];constructor <;> linarith)
      (by rw [abs_le];constructor <;> linarith) y x
  have hh : H (y+x)*H (y-x) ≤ H y ^ 2 * exp (-x^2+(t/2*x)^2) := by
    have h := mix_prod (d := 0) (e := t) (c := t/2) (R := t/2) (le_refl 0) ha.le hb.le
      (by rw [abs_le];constructor <;> linarith) (by rw [abs_le];constructor <;> linarith)
      (by rw [abs_le];constructor <;> linarith) y x
    simpa only [H,A,B,G,zero_mul,zero_add] using h
  let C := fun z => U z * B z / D z
  have he (z) : crossTerm u a b z t g = C z := by simp [crossTerm,C,D,U,A,B,G,coeff]
  have he' (z) : squareTerm u a b z t g = C z * B z / H z := by
    simp only [squareTerm, he,H,B,A,G,sub_zero,mul_div_assoc]
  have hC (z) : 0 ≤ C z :=
    div_nonneg (mul_nonneg (hU z) (hB z).le) (hD z).le
  have hS (z) : 0 ≤ C z * B z / H z :=
    div_nonneg (mul_nonneg (hC z) (hB z).le) (hH z).le
  have hN : (U y*B y)^2 * exp (-2*x^2) ≤ (U (y+x)*B (y+x))*(U (y-x)*B (y-x)) := by
    rw [mul_mul_mul_comm (U (y+x)),show U (y+x)*U (y-x) = U y^2*exp (-x^2) from prodG _ _ _ _,
      show B (y+x)*B (y-x) = B y^2*exp (-x^2) from prodG _ _ _ _,mul_pow,
      mul_mul_mul_comm (U y ^2),← exp_add,show -x^2+ -x^2 = -2*x^2 by ring]
  have hC' : C y ^ 2 * exp (-(2-1+((t+g)/2)^2)*x^2) ≤ C (y+x)*C (y-x) :=
    quotient_prod (hD _) (hD _) (hD _) hN hd
  simp only [he,he']
  constructor
  · apply pair_from_product (hC _) (hC _) (hC _)
    apply le_trans _ hC'
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [exp_le_exp]
    unfold tripleCurvature
    linarith [sq_nonneg (t*x)]
  · apply pair_from_product (hS _) (hS _) (hS _)
    have h' : (C y*B y)^2 * exp (-(2+((t+g)/2)^2)*x^2) ≤
        (C (y+x)*B (y+x))*(C (y-x)*B (y-x)) := by
      rw [mul_mul_mul_comm (C (y+x)),show B (y+x)*B (y-x) = B y^2*exp (-x^2) from prodG _ _ _ _]
      apply le_trans _ (mul_le_mul_of_nonneg_right hC' (by positivity : 0 ≤ B y^2*exp (-x^2)))
      rw [mul_pow,mul_mul_mul_comm (C y ^ 2),← exp_add,
        show -(2-1+((t+g)/2)^2)*x^2 + -x^2 = -(2+((t+g)/2)^2)*x^2 by ring]
    rw [show tripleCurvature t g = 2+((t+g)/2)^2-1+(t/2)^2 by unfold tripleCurvature;ring]
    exact quotient_prod (hH _) (hH _) (hH _) h' hh

theorem triple_continuous {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (t g : ℝ) :
    Continuous (fun y => crossTerm u a b y t g) ∧
    Continuous (fun y => squareTerm u a b y t g) := by
  have h : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hc : Continuous (fun y => crossTerm u a b y t g) := by
    unfold crossTerm coeff
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro y
      have := gaussianPDFReal_pos 0 1 y one_ne_zero
      have := gaussianPDFReal_pos 0 1 (y-t) one_ne_zero
      have := gaussianPDFReal_pos 0 1 (y+g) one_ne_zero
      positivity
  refine ⟨hc,hc.mul ?_⟩
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro y
    have := gaussianPDFReal_pos 0 1 y one_ne_zero
    have := gaussianPDFReal_pos 0 1 (y-t) one_ne_zero
    positivity

def tripleSum (f : ℝ → ℝ) (K y : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (1/20)*f (y+i/20+1/40)*(1-K*(1/20)^2/24)

theorem tripleSum_interval {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (hp : ∀ m x, 2*f m*(1-K*x^2/2) ≤ f (m+x)+f (m-x))
    (y : ℝ) (n : ℕ) : tripleSum f K y n ≤ ∫ z in y..y+n/20, f z := by
  unfold tripleSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he := midpoint_cell hf (show (0:ℝ) ≤ 1/20 by norm_num) (hp (y+n/20+1/40))
    rw [show y+n/20+1/40-1/20/2 = y+n/20 by ring,
      show y+n/20+1/40+1/20/2 = y+(↑(n+1):ℝ)/20 by push_cast;ring] at he
    exact (add_le_add ih he).trans_eq
      (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _))

theorem triple_quadrature {u a b t g : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (y : ℝ) (n : ℕ) :
    tripleSum (fun z => crossTerm u a b z t g) (tripleCurvature t g) y n ≤
      (∫ z in y..y+n/20, crossTerm u a b z t g) ∧
    tripleSum (fun z => squareTerm u a b z t g) (tripleCurvature t g) y n ≤
      ∫ z in y..y+n/20, squareTerm u a b z t g := by
  obtain ⟨hc,hd⟩ := triple_continuous hu ha hb t g
  exact ⟨tripleSum_interval hc (fun m x => (triple_pair hu ha hb ht hg m x).1) y n,
    tripleSum_interval hd (fun m x => (triple_pair hu ha hb ht hg m x).2) y n⟩

end
end Witsenhausen.ChainCertificate
