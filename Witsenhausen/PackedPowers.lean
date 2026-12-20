module
public import Witsenhausen.ShortMix
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Packed

/-! A geometric quotient packs all 408 signed endpoint powers in one
integer. Linearity permits summing the weighted endpoint vectors before
extracting individual powers. -/

def code (B : ℤ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | n+1 => f (n+1) + code B f n * B

theorem code_add (B : ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    code B (fun i => f i + g i) n = code B f n + code B g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [code,ih]; ring

theorem code_scale (B a : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    code B (fun i => a*f i) n = a * code B f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [code,ih]; ring

theorem code_sum {ι : Type} (B : ℤ) (s : Finset ι) (f : ι → ℕ → ℤ) (n : ℕ) :
    code B (fun i => ∑ j ∈ s, f j i) n = ∑ j ∈ s, code B (f j) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [code,ih,Finset.sum_mul,Finset.sum_add_distrib]

theorem geometric (B t : ℤ) (n : ℕ) :
    B^(n+1) = t^(n+1) + code B (fun i => t^i) n * (B-t) := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [pow_succ B (n+1),ih,code]
    ring

theorem quotient (B t : ℤ) (n : ℕ) (hn : 0 ≤ t^(n+1)) (hu : t^(n+1) < B-t) :
    B^(n+1) / (B-t) = code B (fun i => t^i) n := by
  rw [geometric B t n,Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt hn hu,zero_add]

theorem digit (B : ℤ) (hb : 0 < B) (f : ℕ → ℤ) (n k : ℕ) (hk : k ≤ n)
    (h : ∀ i ≤ n, 0 ≤ f i ∧ f i < B) :
    code B f n / B^(n-k) % B = f k := by
  induction n with
  | zero =>
    have hk' : k = 0 := by omega
    rw [hk',code,Nat.sub_self,pow_zero,Int.ediv_one,Int.emod_eq_of_lt (h 0 le_rfl).1
      (h 0 le_rfl).2]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := h (n+1) le_rfl
    by_cases hm : k = n+1
    · rw [hm,Nat.sub_self,pow_zero,Int.ediv_one,code,Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt hl hu]
    rw [show n+1-k = n-k+1 by omega,pow_succ',← Int.ediv_ediv_of_nonneg hb.le,
      code,Int.add_mul_ediv_right _ _ hb.ne',Int.ediv_eq_zero_of_lt hl hu,zero_add]
    exact ih (by omega) fun i hi => h i (by omega)

def radix : ℤ := 2^3600
def powers (t : ℤ) := radix^408 / (radix-t)

theorem powers_eq (t : ℤ) (ht : |t| ≤ 161) :
    powers t = code radix (fun i => t^i) 407 := by
  refine quotient radix t 407 (Even.pow_nonneg (show Even 408 by decide) t) ?_
  have he : t^408 ≤ (161:ℤ)^408 :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht _)
  have hh : (161:ℤ)^408 + 161 < radix := by decide +kernel
  have hl := (abs_le.mp ht).2
  change t^408 < radix-t
  omega

def bias : ℤ := 2^3599
def read (p : ℤ) (k : ℕ) :=
  (p + bias * powers 1) / radix^(407-k) % radix - bias

theorem read_code (f : ℕ → ℤ) (h : ∀ i ≤ 407, |f i| < bias) (k : ℕ) (hk : k ≤ 407) :
    read (code radix f 407) k = f k := by
  have hb : radix = bias+bias := by decide +kernel
  have hp : 0 < radix := by decide +kernel
  have hr (i : ℕ) (hi : i ≤ 407) :
      0 ≤ f i + bias ∧ f i + bias < radix := by
    have hh := abs_lt.mp (h i hi)
    omega
  rw [read,powers_eq 1 (by decide),← code_scale,← code_add]
  simp only [one_pow,mul_one]
  rw [digit _ hp _ _ _ hk hr,add_sub_cancel_right]

def aggregate {ι : Type} (s : Finset ι) (a t : ι → ℤ) :=
  ∑ i ∈ s, a i * powers (t i)

theorem read_aggregate {ι : Type} (s : Finset ι) (a t : ι → ℤ)
    (hs : s.card ≤ 1600) (ha : ∀ i ∈ s, |a i| ≤ 2^420)
    (ht : ∀ i ∈ s, |t i| ≤ 161) (k : ℕ) (hk : k ≤ 407) :
    read (aggregate s a t) k = ∑ i ∈ s, a i * t i ^ k := by
  let f := fun k => ∑ i ∈ s, a i * t i ^ k
  have hh (j : ℕ) (hj : j ≤ 407) : |f j| < bias := by
    unfold f
    apply (Finset.abs_sum_le_sum_abs _ _).trans_lt
    have hi (i : ι) (hi : i ∈ s) : |a i*t i^j| ≤ 2^420*(161:ℤ)^407 := by
      rw [abs_mul,abs_pow]
      exact mul_le_mul (ha i hi) ((pow_le_pow_left₀ (abs_nonneg _) (ht i hi) j).trans
        (pow_le_pow_right₀ (by decide) hj)) (by positivity) (by positivity)
    apply (Finset.sum_le_sum hi).trans_lt
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (s.card:ℤ) ≤ 1600 by exact_mod_cast hs)
      (by positivity)).trans_lt (by decide +kernel)
  have he : aggregate s a t = code radix f 407 := by
    unfold aggregate f
    rw [code_sum radix s (fun i j => a i * t i^j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [powers_eq _ (ht i hi),code_scale]
  rw [he,read_code _ hh _ hk]

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Packed
