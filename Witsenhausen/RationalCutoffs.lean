module

public import Witsenhausen.OptimalStrategiesAndCost

@[expose] public section

namespace Witsenhausen.Numeric

structure Params where
  B : ℕ
  H : ℕ
  R : ℕ
  T : ℕ
  S : ℕ
  W : ℕ
  m : ℕ
  l : ℕ
  nu : ℕ
  nt : ℕ
  d : ℕ
deriving Repr

def weight (j : ℕ) : ℚ :=
  if j = 0 then 1 else (4 / ((Nat.sqrt (j-1) + 1 : ℕ) : ℚ)) ^ j

def ceilQ (x : ℚ) : ℕ := x.ceil.toNat

/-- Smallest nonnegative binary precision with x < 2^n. -/
def depth (x : ℚ) : ℕ := x.floor.toNat.log2 + if x < 1 then 0 else 1

def riskBound (B : ℕ) : ℕ := 8 + 2*B^2

def actionCutoff (k σ : ℚ) (B R : ℕ) : ℕ :=
  let a := 2*σ*R+1
  let q := (riskBound B : ℚ)/k
  (a.num.toNat + Nat.sqrt ((q*a.den^2).floor.toNat)) / a.den + 1

def tailFactor (k σ : ℚ) (B T : ℕ) : ℚ :=
  3*k*σ^2+2*riskBound B+54*(T:ℚ)^2+6*(B:ℚ)^2+36

def tolerance (p : ℕ) : ℚ := 1/(32*2^p)

def first (test : ℕ → Bool) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => if test a then a else first test (a+1) n

theorem first_spec (test : ℕ → Bool) (a n : ℕ) :
    a ≤ first test a n ∧ first test a n ≤ a+n ∧
    (test (a+n) = true → test (first test a n) = true) ∧
    ∀ i, a ≤ i → i < first test a n → test i = false := by
  induction n generalizing a with
  | zero => simp [first]; omega
  | succ n ih =>
    simp only [first]
    split
    · simp_all
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (a+1)
      refine ⟨by omega, by omega, fun h => h₃ (by rwa [show a+1+n=a+(n+1) by omega]), ?_⟩
      intro i hi hi'
      by_cases h : i = a
      · subst i; simp_all
      · exact h₄ i (by omega) hi'

/-- Search even R = 2n. The slack cap uses n² ≥ 2n + depth and
the quadratic growth of the tail prefactor relative to n=1. -/
def radius (k σ : ℚ) (B p : ℕ) : ℕ :=
  let f := fun n => tailFactor k σ B (actionCutoff k σ B (2*n)) / tolerance p
  2 * first (fun n => decide (f n < 2^(n^2))) 1 (depth (f 1) + 2)

/-- Closed geometric remainder for the norm bound. -/
def tailK (m : ℕ) : ℚ := (((m:ℚ)+3)^2+2)/2^m

theorem tailK_step (m : ℕ) :
    tailK m = ((m:ℚ)+2)^2 / 2^(m+1) + tailK (m+1) := by
  unfold tailK
  push_cast
  rw [pow_succ]
  ring

def normBound (S m : ℕ) : ℚ :=
  1 + (∑ j ∈ Finset.range (m+1), ((j:ℚ)+1)^2 * weight j * (S:ℚ)^j) + tailK m

def b0 (H S : ℕ) : ℚ := 1 / 2^(2*H*(1+S))

def amplification (H S m : ℕ) : ℚ :=
  let b := b0 H S
  1/b + normBound S m / b^2

/-- Start at the analytic Taylor threshold and test successive orders. -/
def order (H S W p : ℕ) : ℕ :=
  let base := 64*(S+1)^2
  let f := fun n => 8*(W:ℚ)*amplification H S n / tolerance p
  first (fun n => decide (f n * ((n:ℚ)+2) < 2^n)) base (2*depth (f base)+8)

def digits (H S W p m : ℕ) : ℕ :=
  depth (8*(W:ℚ)*amplification H S m * normBound S m / tolerance p)

def meshDepth (k σ : ℚ) (p H R T S W m : ℕ) : ℕ :=
  let K := normBound S m
  let b := b0 H S
  let G := 2 + K/b + K*(K+H)/b^2
  let E := 2*k*(T+σ*R)*(1+σ)+2*W*(1+2*G)
  depth (4*E/tolerance p)

def rho (k σ : ℚ) (p H R T S W m : ℕ) : ℚ :=
  1 / 2^(meshDepth k σ p H R T S W m)

def params (k σ : ℚ) (p : ℕ) : Params :=
  let B := ceilQ (2+2*σ)
  let H := ceilQ (2+2*σ+2*σ^2)
  let R := radius k σ B p
  let T := actionCutoff k σ B R
  let S := T+R
  let W := 3*T+2*R+B+1
  let m := order H S W p
  let l := digits H S W p m
  let shift := 2^(meshDepth k σ p H R T S W m)
  let nu := 2*R*shift
  let nt := 2*T*shift
  let P := k*(T+σ*R)^2+(W:ℚ)^2
  let d := depth (128*nu*(P+1)/tolerance p)
  ⟨B,H,R,T,S,W,m,l,nu,nt,d⟩


theorem depth_spec (x : ℚ) (n : ℕ) : depth x ≤ n ↔ x < 2^n := by
  unfold depth
  split
  · have he : x.floor.toNat = 0 := by
      have : x.floor < 1 := by
        change ⌊x⌋ < 1
        rw [Int.floor_lt]; simpa
      omega
    have h1 : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
    simp [he, show x < 2^n by linarith]
  · have hx : 1 ≤ x.floor := by
      change 1 ≤ ⌊x⌋
      rw [Int.le_floor]; push_cast; linarith
    rw [Nat.succ_le_iff, Nat.log2_lt (by omega)]
    have hh : x.floor.toNat < 2^n ↔ x.floor < (2:ℤ)^n := by
      rw [show (2:ℤ)^n = ((2^n:ℕ):ℤ) by push_cast; rfl]
      omega
    rw [hh]
    change ⌊x⌋ < (2:ℤ)^n ↔ _
    rw [Int.floor_lt]
    push_cast
    rfl

theorem weight_cast (j : ℕ) : (weight j : ℝ) = weightD j := by
  unfold weight weightD
  by_cases hj : j = 0
  · simp [hj]
  have he : Nat.ceil (Real.sqrt (j : ℝ)) = Nat.sqrt (j-1)+1 := by
    apply le_antisymm
    · rw [Nat.ceil_le, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hh := Nat.sqrt_lt.mp (Nat.lt_succ_self (Nat.sqrt (j-1)))
      simp only [Nat.succ_eq_add_one] at hh
      rw [sq]
      exact_mod_cast (show j ≤ (Nat.sqrt (j-1)+1)*(Nat.sqrt (j-1)+1) by omega)
    · apply Nat.succ_le_of_lt
      apply Nat.lt_ceil.mpr
      rw [Real.lt_sqrt (by positivity), sq]
      have hh := Nat.sqrt_le (j-1)
      exact_mod_cast (show Nat.sqrt (j-1)*Nat.sqrt (j-1) < j by omega)
  simp [hj, he]

end Witsenhausen.Numeric

