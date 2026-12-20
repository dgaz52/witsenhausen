module
public import Witsenhausen.SmallMass
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small

theorem mass_pos (k i v : ℕ) : 0 < (mass k i v).2 := by
  have h := (local_spec (weights_spec (node k) i) (v/160)).2.2
  rw [node, ← mass_eq] at h
  have hp := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (ProbabilityTheory.gaussianPDFReal_pos _ _ _ one_ne_zero)) h
  by_contra hn
  simp [Rational.unpack, Nat.eq_zero_of_not_pos hn] at hp

theorem lower_product {x y u v z s : ℕ}
    (hx : x*D ≤ u) (hy : y*D ≤ v) (hz : z ≤ s*D) (hp : 0 < z) :
    x*y/s * B ≤ u*v/(z*10^215) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ ≤ x*y/s * B * (s*D*10^215) := by gcongr
    _ = x*y/s*s * D * D := by unfold B D; ring
    _ ≤ x*y * D * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ = (x*D)*(y*D) := by ring
    _ ≤ _ := Nat.mul_le_mul hx hy

def cell (u a b : FixedMass) :=
  let c := u.1*b.1/(u.2+a.2+b.2)
  (c*b.1/(a.2+b.2),c)

theorem cell_le {U A X u a x : FixedMass}
    (hu : Encloses U u) (ha : Encloses A a) (hx : Encloses X x) (hp : 0 < X.2) :
    (cell u a x).1 * B ≤ (intCell U A X).1 ∧ (cell u a x).2 * B ≤ (intCell U A X).2 := by
  have hd : A.2+X.2 ≤ (a.2+x.2)*D := by rw [add_mul];exact Nat.add_le_add ha.2 hx.2
  have hz : U.2+A.2+X.2 ≤ (u.2+a.2+x.2)*D := by
    rw [add_assoc,add_assoc,add_mul]
    exact Nat.add_le_add hu.2 hd
  let c := u.1*x.1/(u.2+a.2+x.2)
  have hc : c*B ≤ (intCell U A X).2 := lower_product hu.1 hx.1 hz (by omega)
  refine ⟨?_,hc⟩
  change c*x.1/(a.2+x.2)*B ≤ (intCell U A X).2*X.1/(A.2+X.2)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  calc
    _ ≤ c*x.1/(a.2+x.2)*B*((a.2+x.2)*D) := by gcongr
    _ = c*x.1/(a.2+x.2)*(a.2+x.2)*B*D := by ring
    _ ≤ c*x.1*B*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ = c*B*(x.1*D) := by ring
    _ ≤ _ := Nat.mul_le_mul hc hx.1

end Witsenhausen.ChainCertificate.Rational.Fixed.Small
