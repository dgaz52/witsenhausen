module
public import Witsenhausen.FastBinaryTransport
@[expose] public section

/-! A positive truncated geometric expansion for many source scalings.
The moments depend on the reference knot alone. The proof works for any
truncation order, including zero. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary

def moment (y z h : ℕ) : ℕ → ℕ
  | 0 => h/z
  | r+1 => moment y z (h/z*y) r

def polynomial (a b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0*a^n + (a-b)*polynomial a b n (fun j => f (j+1))

theorem polynomial_le {a b y z K : ℕ} (hK : K+(a-b)*y ≤ a*z) (n h : ℕ) :
    polynomial a b n (moment y z h) * K ≤ a^n*h := by
  induction n generalizing h with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [polynomial,add_mul,mul_assoc (a-b)]
    simp only [moment]
    calc
      _ ≤ h/z*a^n*K + (a-b)*(a^n*(h/z*y)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih _)) _
      _ = a^n*(h/z)*(K+(a-b)*y) := by ring
      _ ≤ a^n*(h/z)*(a*z) := Nat.mul_le_mul_left _ hK
      _ = a^(n+1)*(h/z*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem polynomial_add (a b n : ℕ) (f g : ℕ → ℕ) :
    polynomial a b n (fun j => f j + g j) = polynomial a b n f + polynomial a b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [polynomial,polynomial,polynomial,ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

def features (x y : ℕ) := moment y (x+y+32768) (x*y)

def project (a b n : ℕ) (f : ℕ → ℕ) := polynomial a b n f * (a*b)

theorem project_le {x y p q P Q : ℕ} {X Y : FixedMass}
    (hx : Relative x p P X) (hy : Relative y q Q Y)
    (hP : 0 < P) (hQ : 0 < Q) (hp : P ≤ 4*p) (hab : q*P ≤ p*Q) (n : ℕ) :
    project (p*Q) (q*P) n (features x y) ≤ (raw X Y + 1) * (P*Q*(p*Q)^n) := by
  rcases hx with ⟨h1,h2,hpos⟩
  rcases hy with ⟨h3,h4,_⟩
  let a := p*Q
  let b := q*P
  let R := P*Q
  let K := (X.2+Y.2)*R
  have hr : 0 < R := Nat.mul_pos hP hQ
  have hK : K+(a-b)*y ≤ a*(x+y+32768) := by
    have h0 : R ≤ 4*a := by unfold R a; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hp
    calc
      _ = X.2*P*Q+Y.2*Q*P+(a-b)*y := by unfold K R; ring
      _ ≤ (x*p+4096*P)*Q+(y*q+4096*Q)*P+(a-b)*y :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_right _ h4)) _
      _ = a*x+8192*R+(b+(a-b))*y := by unfold a b R; ring
      _ ≤ _ := by
        rw [Nat.add_sub_of_le (show b ≤ a from hab), mul_add a (x+y),mul_add a x]
        omega
  have hxy : x*y*(a*b) ≤ X.1*Y.1*(R*R) := by
    calc
      _ = (x*p)*(y*q)*R := by unfold a b R; ring
      _ ≤ (X.1*P)*(Y.1*Q)*R := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h3)
      _ = _ := by unfold R; ring
  have hd : X.1*Y.1 ≤ (raw X Y+1)*(X.2+Y.2) := by
    unfold raw
    rw [Nat.mul_comm _ (X.2+Y.2)]
    exact (Nat.lt_mul_div_succ _ (by omega : 0 < X.2+Y.2)).le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < K by unfold K; positivity)
  change polynomial a b n (features x y)*(a*b)*K ≤ (raw X Y+1)*(R*a^n)*K
  calc
    _ = polynomial a b n (features x y)*K*(a*b) := by ring
    _ ≤ a^n*(x*y)*(a*b) := Nat.mul_le_mul_right _ (polynomial_le hK n _)
    _ = a^n*(x*y*(a*b)) := by ring
    _ ≤ a^n*(X.1*Y.1*(R*R)) := Nat.mul_le_mul_left _ hxy
    _ ≤ a^n*((raw X Y+1)*(X.2+Y.2)*(R*R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
    _ = _ := by unfold K; ring

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
