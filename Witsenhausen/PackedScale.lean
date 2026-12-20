module
public import Witsenhausen.PackedEdges
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch

def high (x c : ℕ) := x*c / 2^64

theorem shifted_mul (x c j : ℕ) (hc : c < 2^64)
    (prev : j = 0 ∨ lane (j-1) x = 0) :
    (x*c) / 2^(64*j) = (x / 2^(64*j))*c := by
  have hl : x % 2^(64*j) * c < 2^(64*j) := by
    cases j with
    | zero => simp [Nat.mod_one]
    | succ j =>
      simp only [Nat.succ_ne_zero,false_or,Nat.add_sub_cancel] at prev
      rw [mod_pow_succ_lane,prev,mul_zero,add_zero,show 64*(j+1) = 64*j+64 by ring,pow_add]
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt (Nat.mod_lt _ (by positivity))) hc (by positivity)
  have h : x*c = x % 2^(64*j)*c + 2^(64*j)*(x/2^(64*j)*c) := by
    rw [← mul_assoc,← add_mul,Nat.mod_add_div]
  rw [h,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hl,zero_add]

theorem lane_high (x c j : ℕ) (hc : c < 2^64)
    (prev : j = 0 ∨ lane (j-1) x = 0)
    (next : lane (j+1) x = 0) :
    lane (j+1) (x*c) = high (lane j x) c := by
  let r := 2^64
  have hx : x / 2^(64*j) = lane j x + r*(r*(x/2^(64*(j+1))/r)) := by
    have h1 := Nat.mod_add_div (x/2^(64*j)) r
    have h2 := Nat.mod_add_div (x/2^(64*(j+1))) r
    rw [lane,Nat.shiftRight_eq_div_pow] at next
    rw [show x / 2^(64*j) / r = x / 2^(64*(j+1)) by
      rw [Nat.div_div_eq_div_mul,show 64*(j+1) = 64*j+64 by ring,pow_add]] at h1
    change x / 2^(64*(j+1)) % r = 0 at next
    rw [next,zero_add] at h2
    rw [h2,lane,Nat.shiftRight_eq_div_pow]
    exact h1.symm
  have hr : 0 < r := by unfold r; positivity
  have hl : lane j x * c / r < r :=
    (Nat.div_lt_iff_lt_mul hr).mpr (Nat.mul_lt_mul_of_le_of_lt (lane_lt _ _).le hc hr)
  change ((x*c) >>> (64*(j+1))) % r = lane j x*c / r
  rw [Nat.shiftRight_eq_div_pow,show 64*(j+1) = 64*j+64 by ring,pow_add,← Nat.div_div_eq_div_mul,
    shifted_mul x c j hc prev,hx,add_mul,mul_assoc r,mul_assoc r,Nat.add_mul_div_left _ _ hr,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]


noncomputable def mask (n p : ℕ) := vector (fun i => if i%2=p then 2^64-1 else 0) (n+1)

theorem select {j n : ℕ} (hj : j ≤ n) (p x : ℕ) :
    lane j (x &&& mask n p) = if j%2=p then lane j x else 0 := by
  rw [lane_land,mask,lane_vector (fun i _ => by split <;> norm_num) (by omega : j < n+1)]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (lane_lt _ _)]
  · simp

noncomputable def half (n x c p : ℕ) :=
  let m := mask n p
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land x m) c) 64) m

noncomputable def column (n x c : ℕ) := Nat.lor (half n x c 0) (half n x c 1)

theorem half_spec {n j c : ℕ} (x p : ℕ) (hj : j < n) (hc : c < 2^64) :
    lane j (half n x c p) = if j%2=p then high (lane j x) c else 0 := by
  change lane j (cut ((x &&& mask n p)*c) 1 &&& mask n p) = _
  rw [select hj.le,lane_cut,add_comm 1]
  split
  · rename_i h
    rw [lane_high _ _ j hc,select hj.le,ite_eq_left h]
    · by_cases e : j = 0
      · exact Or.inl e
      · right
        rw [select (by omega : j-1 ≤ n),ite_eq_right (by omega : (j-1)%2 ≠ p)]
    · rw [select (by omega : j+1 ≤ n),ite_eq_right (by omega : (j+1)%2 ≠ p)]
  · rfl

theorem column_spec {n j c : ℕ} (x : ℕ) (hj : j < n) (hc : c < 2^64) :
    lane j (column n x c) = high (lane j x) c := by
  change lane j (half n x c 0 ||| half n x c 1) = _
  rw [lane_lor,half_spec x 0 hj hc,half_spec x 1 hj hc]
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h|h <;> simp [h]

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
