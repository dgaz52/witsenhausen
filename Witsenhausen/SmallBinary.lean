module
public import Witsenhausen.SmallCell
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small

def quotient (a b : FixedMass) (j : ℕ) :=
  a.1*b.1/(a.2+b.2)*j*j*(3932134400-j*j)/(512000*3932160000)

theorem quotient_le {A X a x : FixedMass}
    (ha : Encloses A a) (hx : Encloses X x) (hp : 0 < X.2) (j : ℕ) :
    quotient a x j * B ≤ piece A X j := by
  have hd : A.2+X.2 ≤ (a.2+x.2)*D := by rw [add_mul];exact Nat.add_le_add ha.2 hx.2
  let d := (A.2+X.2)*10^215
  have pos : 0 < d := by unfold d; positivity
  let c := a.1*x.1/(a.2+x.2)
  have hc : c*B*d ≤ A.1*X.1 := (Nat.le_div_iff_mul_le pos).mp (lower_product ha.1 hx.1 hd (by omega))
  let f := j*j*(3932134400-j*j)
  have hq : quotient a x j * (512000*3932160000) ≤ c*f := by
    unfold quotient c f
    simpa only [mul_assoc] using Nat.div_mul_le_self
      (a.1*x.1/(a.2+x.2)*j*j*(3932134400-j*j)) (512000*3932160000)
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ = quotient a x j * (512000*3932160000) * B * d := by unfold d; ring
    _ ≤ c*f*B*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)
    _ = c*B*d*f := by ring
    _ ≤ A.1*X.1*f := Nat.mul_le_mul_right _ hc
    _ = _ := by unfold f; ring

theorem round_total {f g : ℕ → ℕ} (n : ℕ)
    (h : ∀ i < n, f i * B ≤ g i) : total f n / 10^6 ≤ total g n / 10^28 := by
  have he : total f n * B ≤ total g n := by
    rw [total_eq,total_eq,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rw [show (10:ℕ)^28 = 10^6 * B by decide, ← mul_assoc]
  exact (Nat.mul_le_mul_right B (Nat.div_mul_le_self _ _)).trans he

def binary18 (M : ℕ → ℕ → FixedMass) (i j : ℕ) :=
  total (fun n => quotient (M (i-1) (gap (j+2*n) 959)) (M i (gap (2*n) (959+j))) j) 960 / 10^6

theorem binary18_le (k i j : ℕ) (hj : j ≤ 923) :
    binary18 (mass18 k) i j ≤ binaryQ (node k) i j := by
  rw [← entry_eq k i j hj, entry,binary18]
  apply round_total
  intro n _
  exact quotient_le (mass18_valid _ _ _) (mass18_valid _ _ _) (mass_pos _ _ _) _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small
