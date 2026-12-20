module

public import Witsenhausen.BinaryMidpoint
public import Witsenhausen.TableBound

@[expose] public section

/-!
# Splitting off the triple and mixed corrections

Write the full square coefficient as the binary coefficient, two unilateral
increments, and their mixed difference. The latter increases in both
outer masses. This permits interval estimates in which the outer masses
are first reduced, and only then the central masses are enclosed.
-/

open MeasureTheory ProbabilityTheory Real Filter
namespace Witsenhausen.ChainCertificate
noncomputable section

def increment (U A B : ℝ) := U*B^2/((A+B)*(A+B+U))

def mixedNumerator (A B U R : ℝ) :=
  U*R*(2*A*B*(A+B) + U*B*(B+2*A) + R*A*(A+2*B) + U*R*(A+B))

def mixedDenominator (A B U R : ℝ) :=
  (A+B)*(A+B+U)*(A+B+R)*(A+B+U+R)

def mixed (A B U R : ℝ) := mixedNumerator A B U R / mixedDenominator A B U R

theorem mixed_nonneg {A B U R : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 ≤ U)
    (hr : 0 ≤ R) : 0 ≤ mixed A B U R := by
  unfold mixed mixedNumerator mixedDenominator
  positivity

theorem mixed_difference {A B U R : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hu : 0 ≤ U) (hr : 0 ≤ R) :
    mixed A B U R = coeff (A+U) 0 (B+R) - coeff (A+U) 0 B -
      coeff A 0 (B+R) + coeff A 0 B := by
  have e := correction_identity ha hb hu hr
  have e1 := correction_identity ha hb hu (le_refl (0:ℝ))
  have e2 := correction_identity ha hb (le_refl (0:ℝ)) hr
  simp only [zero_mul,mul_zero,zero_div,add_zero] at e1 e2
  unfold mixed mixedNumerator mixedDenominator
  linarith only [e,e1,e2]

theorem mixed_mono {A B U R U' R' : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hu : 0 ≤ U) (hr : 0 ≤ R) (hu' : U ≤ U') (hr' : R ≤ R') :
    mixed A B U R ≤ mixed A B U' R' := by
  have h1 := mixed_nonneg (add_nonneg ha.le hu) hb.le (sub_nonneg.mpr hu') hr
  have h2 := mixed_nonneg ha.le (add_nonneg hb.le hr) (hu.trans hu') (sub_nonneg.mpr hr')
  rw [mixed_difference (by positivity) hb (sub_nonneg.mpr hu') hr,
    show A+U+(U'-U)=A+U' by ring] at h1
  rw [mixed_difference ha (by positivity) (hu.trans hu') (sub_nonneg.mpr hr'),
    show B+R+(R'-R)=B+R' by ring] at h2
  rw [mixed_difference ha hb hu hr,mixed_difference ha hb (hu.trans hu') (hr.trans hr')]
  linarith

theorem mixed_interval {A B U R a b u v a' b' : ℝ}
    (ha : 0 < A) (hb : 0 < B) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (ha1 : a ≤ A) (hb1 : b ≤ B) (hu : u ≤ U) (hv : v ≤ R) (ha2 : A ≤ a') (hb2 : B ≤ b') :
    mixedNumerator a b u v / mixedDenominator a' b' u v ≤ mixed A B U R := by
  have : 0 < a' := ha.trans_le ha2
  have : 0 < b' := hb.trans_le hb2
  apply le_trans _ (mixed_mono ha hb hu0 hv0 hu hv)
  unfold mixed mixedNumerator mixedDenominator
  gcongr

def triplePart (I : Finset ℕ) (w s : ℕ → ℝ) (i : ℕ) :=
  let U := previous I w i
  let A := mass I w i
  let B := mass I w (i+1)
  let R := mass I w (i+2)
  (increment U A B + increment R B A) * gap s i ^ 2 +
    coeff U A B * (2 * gap s (i-1) * gap s i)

def mixedPart (I : Finset ℕ) (w s : ℕ → ℝ) (i : ℕ) :=
  mixed (mass I w i) (mass I w (i+1)) (previous I w i) (mass I w (i+2)) * gap s i ^ 2

theorem local_split {I : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (s : ℕ → ℝ) (i : ℕ) (hi : i ∈ I) (hj : i+1 ∈ I) :
    localCharge I w s i = coeff (w i) 0 (w (i+1))*gap s i ^ 2 +
      triplePart I w s i + mixedPart I w s i := by
  have hm (j : ℕ) : 0 ≤ mass I w j := by unfold mass; split; exact (hw _).le; exact le_rfl
  have hu : 0 ≤ previous I w i := by unfold previous; split; exact le_rfl; exact hm _
  have h := correction_identity (hw i) (hw (i+1)) hu (hm (i+2))
  dsimp only [localCharge,triplePart,mixedPart]
  rw [show mass I w i = w i from ite_eq_left hi,
    show mass I w (i+1) = w (i+1) from ite_eq_left hj,h]
  unfold mixed mixedNumerator mixedDenominator increment
  rw [add_comm (w (i+1)) (w i)]
  ring

def tripleDensity (r : ℝ) (s : ℕ → ℝ) (y : ℝ) :=
  ∑ i ∈ Finset.range 18, triplePart (Finset.range 19) (likelihood (weight r) s y) s i

def mixedDensity (r : ℝ) (s : ℕ → ℝ) (y : ℝ) :=
  ∑ i ∈ Finset.range 18, mixedPart (Finset.range 19) (likelihood (weight r) s y) s i

def binaryTotal (r : ℝ) (s : ℕ → ℝ) (y : ℝ) :=
  ∑ i ∈ Finset.range 18, coeff (likelihood (weight r) s y i) 0
    (likelihood (weight r) s y (i+1)) * gap s i ^ 2

theorem four_split (r : ℝ) (s : ℕ → ℝ) (y : ℝ) :
    fourDensity (Finset.range 19) (weight r) s 18 y =
      binaryTotal r s y + tripleDensity r s y + mixedDensity r s y := by
  unfold fourDensity binaryTotal tripleDensity mixedDensity
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact local_split (fun j => mul_pos (exp_pos _) (gaussianPDFReal_pos _ _ _ one_ne_zero)) s i
    (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))

end
end Witsenhausen.ChainCertificate
