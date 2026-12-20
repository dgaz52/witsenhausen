module

public import Witsenhausen.TripleAverage

@[expose] public section

/-!
# Tangent bounds for two perturbed Gaussian likelihoods

A weighted tangent inequality for the exponential bounds the new mixture
denominator from below. The cross coefficient and unilateral square
increment then admit explicit exponential upper bounds. The argument
does not require a second derivative of the mixture.
-/

open MeasureTheory ProbabilityTheory Real
namespace Witsenhausen.ChainCertificate
noncomputable section

def tiltMean (U A B p q : ℝ) := (U*p+B*q)/(U+A+B)

private theorem mixture {U A B : ℝ} (hu : 0 ≤ U) (ha : 0 < A) (hb : 0 < B)
    (p q : ℝ) :
    (U+A+B)*exp (tiltMean U A B p q) ≤ U*exp p + A + B*exp q := by
  let m := tiltMean U A B p q
  have he : m*(U+A+B) = U*p + B*q := div_mul_cancel₀ _ (by positivity : 0 < U+A+B).ne'
  have h (x : ℝ) : (x-m+1)*exp m ≤ exp x := by
    simpa only [← exp_add,sub_add_cancel] using
      mul_le_mul_of_nonneg_right (add_one_le_exp (x-m)) (exp_pos m).le
  have h0 := h 0
  rw [exp_zero] at h0
  change (U+A+B)*exp m ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h p) hu, mul_le_mul_of_nonneg_left (h q) hb.le,
    mul_le_mul_of_nonneg_left h0 ha.le,congrArg (fun x => x*exp m) he]

theorem cross_tilt {U A B : ℝ} (hu : 0 ≤ U) (ha : 0 < A) (hb : 0 < B)
    (p q : ℝ) :
    coeff (U*exp p) A (B*exp q) ≤
      coeff U A B * exp (p+q-tiltMean U A B p q) := by
  unfold coeff
  rw [exp_sub,exp_add]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mixture hu ha hb p q))
  exact le_of_eq (by field_simp)

private theorem fraction_tilt {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (q : ℝ) :
    B*exp q/(A+B*exp q) ≤ B/(A+B)*exp (q-B*q/(A+B)) := by
  have hm := mixture (le_refl (0:ℝ)) ha hb 0 q
  simp only [tiltMean,zero_mul,zero_add] at hm
  rw [exp_sub]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hm)
  exact le_of_eq (by field_simp)

theorem square_tilt {U A B : ℝ} (hu : 0 ≤ U) (ha : 0 < A) (hb : 0 < B)
    (p q : ℝ) :
    coeff (U*exp p) A (B*exp q) * (B*exp q/(A+B*exp q)) ≤
      coeff U A B * (B/(A+B)) * exp (p+q-tiltMean U A B p q + (q-B*q/(A+B))) := by
  rw [exp_add (p+q-_),mul_mul_mul_comm]
  exact mul_le_mul (cross_tilt hu ha hb p q) (fraction_tilt ha hb q)
    (by positivity) (by unfold coeff; positivity)

private theorem gauss_scale (w x d : ℝ) :
    w * gaussianPDFReal 0 1 (x-d) = w * gaussianPDFReal 0 1 x * exp (x*d-d^2/2) := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_assoc,mul_assoc,← exp_add]
  congr 3
  ring

private theorem tilt_expand {U A B : ℝ}
    (p q : ℝ) :
    p+q-tiltMean U A B p q = (1-U/(U+A+B))*p + (1-B/(U+A+B))*q := by
  unfold tiltMean
  ring

def crossTerm (u a b y t g : ℝ) :=
  coeff (u*gaussianPDFReal 0 1 (y+g)) (a*gaussianPDFReal 0 1 y)
    (b*gaussianPDFReal 0 1 (y-t))

def squareTerm (u a b y t g : ℝ) :=
  let A := a*gaussianPDFReal 0 1 y
  let B := b*gaussianPDFReal 0 1 (y-t)
  crossTerm u a b y t g * (B/(A+B))

def alpha (U A B : ℝ) := 1 - B/(U+A+B)
def beta (U A B : ℝ) := 1 - U/(U+A+B)

theorem gaussian_tilt {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (y t g x z : ℝ) :
    let U := u*gaussianPDFReal 0 1 (y+g)
    let A := a*gaussianPDFReal 0 1 y
    let B := b*gaussianPDFReal 0 1 (y-t)
    let d := alpha U A B
    let e := beta U A B
    let d' := d + (1-B/(A+B))
    0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ d' ∧ d' ≤ 2 ∧
    crossTerm u a b y x z ≤ crossTerm u a b y t g *
      exp (d*(y-t)*(x-t) + (-e*(y+g))*(z-g)) ∧
    squareTerm u a b y x z ≤ squareTerm u a b y t g *
      exp (d'*(y-t)*(x-t) + (-e*(y+g))*(z-g)) := by
  intro U A B d e d'
  have hU : 0 ≤ U := mul_nonneg hu (gaussianPDFReal_nonneg _ _ _)
  have hA : 0 < A := mul_pos ha (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hB : 0 < B := mul_pos hb (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hd : 0 ≤ d := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hE : 0 ≤ e := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hd1 : d ≤ 1 := sub_le_self _ (by positivity)
  have hE1 : e ≤ 1 := sub_le_self _ (by positivity)
  have hc : 0 ≤ 1-B/(A+B) := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hc1 : 1-B/(A+B) ≤ 1 := sub_le_self _ (by positivity)
  have hd' : 0 ≤ d' := add_nonneg hd hc
  have hd'1 : d' ≤ 2 := by unfold d'; linarith
  let p := (y+g)*(g-z) - (g-z)^2/2
  let q := (y-t)*(x-t) - (x-t)^2/2
  have hup : u*gaussianPDFReal 0 1 (y+z) = U*exp p := by
    simpa only [show y+g-(g-z)=y+z by ring] using gauss_scale u (y+g) (g-z)
  have hbq : b*gaussianPDFReal 0 1 (y-x) = B*exp q := by
    simpa only [show y-t-(x-t)=y-x by ring] using gauss_scale b (y-t) (x-t)
  have hpos : 0 ≤ coeff U A B := by unfold coeff; positivity
  have he : p+q-tiltMean U A B p q = e*p+d*q := tilt_expand (U := U) (A := A) (B := B) p q
  refine ⟨hd,hd1,hE,hE1,hd',hd'1,?_,?_⟩
  · unfold crossTerm
    rw [hup,hbq]
    apply (cross_tilt hU hA hB p q).trans
    apply mul_le_mul_of_nonneg_left _ hpos
    rw [exp_le_exp,he]
    unfold p q
    linarith [mul_nonneg hd (sq_nonneg (x-t)),mul_nonneg hE (sq_nonneg (g-z))]
  · dsimp only [squareTerm,crossTerm]
    rw [hup,hbq]
    apply (square_tilt hU hA hB p q).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hpos (by positivity))
    rw [exp_le_exp,he,show e*p+d*q+(q-B*q/(A+B))=e*p+d'*q by unfold d'; ring]
    unfold p q
    linarith [mul_nonneg hd' (sq_nonneg (x-t)),mul_nonneg hE (sq_nonneg (g-z))]

private theorem coefficient_bound {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (x y : ℝ) :
    |a*x| + |(-b)*y| ≤ 2*|x| + |y| := by
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg ha,abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb')

/-- Pointwise averaging of the cross term, with any nonnegative fixed
prefactor. Inactive outcomes can be dropped. -/
theorem cross_average {u a b t g y C B : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    {X Y F : ℝ → ℝ} (hX : MeshLaw (1/80) t X) (hY : MeshLaw (1/80) g Y)
    (hc : 0 ≤ C) (he : 2*|y-t| + |y+g| ≤ B) (hB : B ≤ 21)
    (hi : Integrable F phase)
    (hF : ∀ z ∈ Set.Ico (0:ℝ) 1, 0 < F z →
      F z * tripleDivisor B ≤ C * crossTerm u a b y (X z) (Y z)) :
    (∫ z, F z ∂phase) ≤ C * crossTerm u a b y t g := by
  have hm := gaussian_tilt hu ha hb y t g
  obtain ⟨hd,hd',he₁,he₂,_⟩ := hm t g
  have hc' : 0 ≤ crossTerm u a b y t g := by
    have h0 := gaussianPDFReal_nonneg 0 1 (y+g)
    have h1 := gaussianPDFReal_nonneg 0 1 y
    have h2 := gaussianPDFReal_nonneg 0 1 (y-t)
    unfold crossTerm coeff
    positivity
  apply triple_average hX hY (mul_nonneg hc hc')
    ((coefficient_bound hd (by linarith) he₁ he₂ (y-t) (y+g)).trans he) hB hi
  intro z hz hp
  refine (hF z hz hp).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (hm (X z) (Y z)).2.2.2.2.2.2.1.trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (le_add_of_nonneg_right (sq_nonneg _))) hc'

/-- Pointwise averaging of the unilateral square term with the true
gap squared or any other nonnegative fixed prefactor. -/
theorem square_average {u a b t g y C B : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    {X Y F : ℝ → ℝ} (hX : MeshLaw (1/80) t X) (hY : MeshLaw (1/80) g Y)
    (hc : 0 ≤ C) (he : 2*|y-t| + |y+g| ≤ B) (hB : B ≤ 21)
    (hi : Integrable F phase)
    (hF : ∀ z ∈ Set.Ico (0:ℝ) 1, 0 < F z →
      F z * tripleDivisor B ≤ C * squareTerm u a b y (X z) (Y z)) :
    (∫ z, F z ∂phase) ≤ C * squareTerm u a b y t g := by
  have hm := gaussian_tilt hu ha hb y t g
  obtain ⟨_,_,he₁,he₂,hd,hd',_⟩ := hm t g
  have hc' : 0 ≤ squareTerm u a b y t g := by
    have h0 := gaussianPDFReal_nonneg 0 1 (y+g)
    have h1 := gaussianPDFReal_nonneg 0 1 y
    have h2 := gaussianPDFReal_nonneg 0 1 (y-t)
    dsimp only [squareTerm,crossTerm,coeff]
    positivity
  apply triple_average hX hY (mul_nonneg hc hc')
    ((coefficient_bound hd hd' he₁ he₂ (y-t) (y+g)).trans he) hB hi
  intro z hz hp
  refine (hF z hz hp).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (hm (X z) (Y z)).2.2.2.2.2.2.2.trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (le_add_of_nonneg_right (sq_nonneg _))) hc'

end
end Witsenhausen.ChainCertificate
