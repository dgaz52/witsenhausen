module
public import Witsenhausen.ShortMix
@[expose] public section

/-! Integer contraction of source and decoder moments. Generate each
binomial row by exact division and add Taylor rows over the running
denominator 2^n n!. No rational reductions occur in either loop. -/
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix

def pair (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ) (l m : ℕ) : ℤ :=
  E (l+2)*D 0 m - 2*(E (l+1)*D 1 m) + E l*D 2 m

def column (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ) (n : ℕ) : ℕ → ℕ × ℤ
  | 0 => (1,0)
  | l+1 =>
    let a := column E D n l
    (a.1*(2*n-l)/(l+1),a.2 + a.1*pair E D l (2*n-l))

def row (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ) (n : ℕ) :=
  (column E D n (min 60 (2*n+1))).2

def partialSum (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => row E D 0
  | n+1 => 2*((n:ℤ)+1)*partialSum E D n + (-1)^(n+1)*row E D (n+1)

def combine (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ) := 398942280401433 * partialSum E D 200

def denominator (a b : ℕ) := 10^15 * (2^200 * Nat.factorial 200) * (a*b)

variable (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ)

theorem column_eq (n k : ℕ) :
    (column E D n k).1 = (2*n).choose k ∧
    (column E D n k).2 = ∑ l ∈ Finset.range k,
      ((2*n).choose l:ℤ)*pair E D l (2*n-l) := by
  induction k with
  | zero => simp [column]
  | succ k ih =>
    rw [column,Finset.sum_range_succ]
    dsimp only
    rw [ih.1,ih.2,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega : 0 < k+1)]
    exact ⟨rfl,rfl⟩

theorem partial_eq (n : ℕ) :
    (partialSum E D n:ℚ) / (2^n * n.factorial) =
      ∑ j ∈ Finset.range (n+1), ((-1/2:ℚ)^j / j.factorial) * (row E D j:ℚ) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,partialSum,Nat.factorial_succ]
    push_cast
    rw [div_pow,pow_succ (2:ℚ)]
    have hn : (n:ℚ)+1 ≠ 0 := by positivity
    have hf : (n.factorial:ℚ) ≠ 0 := by positivity
    field_simp

variable (a b : ℕ) (e : ℕ → ℚ) (d : ℕ → ℕ → ℚ)
  (he : ∀ l < 62, e l = (E l:ℚ)/a)
  (hd : ∀ r < 3, ∀ m < 401, d r m = (D r m:ℚ)/b)

include he hd

theorem row_eq (n : ℕ) (hn : n < 201) :
    (∑ l ∈ Finset.range (2*n+1),
      if l < 60 then factor n l * pairing e d l (2*n-l) else 0) =
    (398942280401433/10^15:ℚ) * (((-1/2:ℚ)^n / n.factorial) * row E D n) / (a*b) := by
  have hr : (Finset.range (2*n+1)).filter (fun l => l < 60) =
      Finset.range (min 60 (2*n+1)) := by ext l; simp [lt_min_iff,and_comm]
  rw [← Finset.sum_filter,hr,row,(column_eq E D _ _).2,Int.cast_sum,
    Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range,lt_min_iff] at hl
  rw [pairing,he _ (by omega),he _ (by omega),he _ (by omega),
    hd 0 (by decide) _ (by omega),hd 1 (by decide) _ (by omega),hd 2 (by decide) _ (by omega)]
  unfold pair factor
  push_cast
  ring

theorem combine_eq :
    shortMix e d = (combine E D:ℚ)/denominator a b := by
  have hr := Finset.sum_congr (s₁:=Finset.range 201) rfl
    (fun n hn => row_eq E D a b e d he hd n (Finset.mem_range.mp hn))
  unfold shortMix
  rw [hr,← Finset.sum_div,← Finset.mul_sum,← partial_eq E D 200]
  unfold combine denominator
  push_cast
  ring

omit he hd in
theorem denominator_pos (ha : 0 < a) (hb : 0 < b) : 0 < denominator a b := by
  unfold denominator
  positivity

def memo {α : Type} (k : ℕ) (f : ℕ → α) :=
  let M := Vector.ofFn fun i : Fin k => f i
  fun i => if h : i < k then M[i] else f i

omit he hd in
theorem memo_eq {α : Type} (k : ℕ) (f : ℕ → α) : memo k f = f := by
  funext i
  simp [memo]

def contraction (E : ℕ → ℤ) (D : ℕ → ℕ → ℤ) :=
  let e := memo 62 E
  let d := memo 3 fun r => memo 401 (D r)
  combine e d

theorem contraction_eq : shortMix e d = (contraction E D:ℚ)/denominator a b := by
  simp only [contraction,memo_eq]
  exact combine_eq E D a b e d he hd

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.IntegerMix
