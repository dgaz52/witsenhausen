module
public import Witsenhausen.RationalBinary
@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace Witsenhausen.ChainCertificate.Rational

def crossQ (U A B : Box) (y x z : ℚ) :=
  down (ratio (localMass U (y+z)) (localMass A y) (localMass B (y-x)))

def squareQ (U A B : Box) (y x z : ℚ) :=
  let V := localMass B (y-x)
  down (crossQ U A B y x z * (V.lo / (plus (localMass A y) V).hi))

theorem crossQ_le {U A B : Box} {u a b : ℝ} (hu : Holds U u) (ha : Holds A a)
    (hb : Holds B b) (hp : 0 < b) (y x z : ℚ) :
    (crossQ U A B y x z:ℝ) ≤ crossTerm u a b y x z := by
  have h1 := local_spec hu (y+z)
  have h2 := local_spec ha y
  have h3 := local_spec hb (y-x)
  have h := ratio_le h1 h2 h3 (mul_pos hp (gaussianPDFReal_pos _ _ _ one_ne_zero))
  have hn := h1.nonneg
  have hm := h2.nonneg
  have ho := h3.nonneg
  push_cast at h hn ho
  unfold crossQ crossTerm
  exact down_le (by unfold coeff; positivity) h

theorem squareQ_le {U A B : Box} {u a b : ℝ} (hu : Holds U u) (ha : Holds A a)
    (hb : Holds B b) (hp : 0 < b) (y x z : ℚ) :
    (squareQ U A B y x z:ℝ) ≤ squareTerm u a b y x z := by
  have h1 := crossQ_le hu ha hb hp y x z
  have h2 := local_spec ha y
  have h3 := local_spec hb (y-x)
  have h := h3.div (h2.add h3)
    (add_pos_of_nonneg_of_pos h2.nonneg (mul_pos hp (gaussianPDFReal_pos _ _ _ one_ne_zero)))
  have hp' := h2.add h3
  have hn := h3.1
  have hm := hp'.nonneg.trans hp'.2.2
  have ho := (down_pos _).trans h1
  have hr := h3.nonneg
  have ht := h2.nonneg
  push_cast at h hr
  unfold squareQ squareTerm
  dsimp only
  apply down_le (mul_nonneg ho (by positivity))
  rw [Rat.cast_mul,Rat.cast_div]
  exact mul_le_mul h1 h (div_nonneg hn hm) ho

end Witsenhausen.ChainCertificate.Rational
