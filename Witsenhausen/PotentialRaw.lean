module
public import Witsenhausen.PotentialBatch
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
open DP Batch

theorem laneRepL_scalar {x : ℕ} (hx : x < 2^64) (n : ℕ) :
    laneRepL x n = laneRepL 1 n * x := by
  have step (v m : ℕ) (hv : v < 2^64) :
      laneRepL v (m+1) = 2^64 * laneRepL v m + v := by
    rw [laneRepL_succ,Nat.shiftLeft_eq,Nat.mul_comm _ (2^64),Nat.or_comm,
        Nat.two_pow_add_eq_or_of_lt hv]
  induction n with
  | zero => change 0 = 0*x; simp
  | succ n ih =>
    rw [step _ _ hx,step 1 n (by decide),ih,Nat.add_mul,one_mul,mul_assoc]

/-- The high four blocks encode total corrections rather than differences.
A field below the ordinary correction is automatically raised to its level. -/
structure Raw where
  base : ℕ → Symbol → ℕ
  cap : ℕ → Symbol → ℕ
  row : ℕ → Symbol → ℕ

namespace Raw

def labels (R : Raw) : Labels where
  base := R.base
  cap := R.cap
  bump j b t := lane (index t none) (R.row j b)
  bonus j b t q := lane (index t (some q)) (R.row j b) - lane (index t none) (R.row j b)

noncomputable def capOk (R : Raw) (j : ℕ) (b : Symbol) : Bool :=
  below 269 ((R.row j b) % 2^(64*269)) (Nat.mul (laneRepL 1 269) (min (2^63-1) (R.cap j b)))

theorem low_lane {i n : ℕ} (hi : i < n) (v : ℕ) :
    lane i (v % 2^(64*n)) = lane i v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_lane,testBit_lane,Nat.testBit_mod_two_pow]
  by_cases hk : k < 64
  · simp [show 64*i+k < 64*n by omega]
  · simp [hk]

theorem extra_eq {R : Raw} {j : ℕ} {b : Symbol} (hc : R.capOk j b = true)
    (hj : j ≠ 0) (t : ℤ) (ht : window t) :
    extra R.labels j b t none = lane (index t none) (R.row j b) := by
  have hi : index t none < 269 := by unfold window at ht; simp only [index]; split <;> omega
  have h := below_sound hc _ hi
  have hx : min (2^63-1) (R.cap j b) < 2^64 := by omega
  change lane (index t none) (R.row j b % 2^(64*269)) ≤
    lane (index t none) (laneRepL 1 269 * min (2^63-1) (R.cap j b)) at h
  rw [low_lane hi,← laneRepL_scalar hx,lane_laneRepL hx,ite_eq_left hi] at h
  have ht' : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht.1
  simp only [extra,labels,hj,ht,not_true_eq_false,or_self,ite_false,ht',Nat.add_zero]
  exact min_eq_right (h.trans (min_le_right _ _))

noncomputable def verify (T : Tables) (R : Raw) (j : ℕ) (a b : Symbol) :=
  let g := spacing a b
  let d := incoming T R.labels j a b none - R.base (j+1) b
  below 1073 (R.row (j+1) b)
    (Nat.mul (laneRepL 1 1073) (min (2^61-1) d) +
      increment R.labels j a g + interaction T j g)

variable {T : Tables} {R : Raw} {j : ℕ} {a b : Symbol}

theorem field_bound
    (hp : R.base (j+1) b ≤ incoming T R.labels j a b none)
    (h : verify T R j a b = true) (t : ℤ) (ht : window t)
    (q : Option Bin) (hq : allowed (j+1) t q) :
    R.base (j+1) b + lane (index t q) (R.row (j+1) b) ≤
      localBound T R.labels j a b t q := by
  obtain ⟨hi,hg,hq'⟩ := index_spec ht hq
  let i := index t q
  have he := below_sound h i hi
  let g := spacing a b
  let v := incoming T R.labels j a b none - R.base (j+1) b
  have hs (k : ℕ) : lane k (spread v + increment R.labels j a g) =
      lane k (spread v) + lane k (increment R.labels j a g) := by
    apply lane_add
    intro u _
    have := spread_lt v u
    have hx : lane u (increment R.labels j a g) < 2^61 := fields_lt _ _ _
    omega
  change lane i (R.row (j+1) b) ≤
    lane i (laneRepL 1 1073 * min (2^61-1) v +
      increment R.labels j a g + interaction T j g) at he
  rw [← laneRepL_scalar (by omega : min (2^61-1) v < 2^64)] at he
  change lane i (R.row (j+1) b) ≤
    lane i (spread v + increment R.labels j a g + interaction T j g) at he
  rw [lane_add i (fun u _ => by
    rw [hs]
    have := spread_lt v u
    have hx : lane u (increment R.labels j a g) < 2^61 := fields_lt _ _ _
    have hy : lane u (interaction T j g) < 2^61 := fields_lt _ _ _
    omega),hs,spread,lane_laneRepL (by omega),ite_eq_left hi,
    interaction,fields_spec,ite_eq_left hi] at he
  have hle := he.trans (Nat.add_le_add
    (Nat.add_le_add (min_le_right _ _) (increment_le _ _ _ _ _)) (min_le_right _ _))
  change gap i = t at hg
  change tag i = q at hq'
  rw [hg,hq'] at hle
  have hinc := incoming_le T R.labels j a b (bucket t)
  unfold localBound
  dsimp only [v,g,i] at hle
  unfold incoming at hinc hp hle ⊢
  omega

theorem verify_sound
    (hp : R.base (j+1) b ≤ incoming T R.labels j a b none)
    (h : verify T R j a b = true) (t : ℤ) (ht : window t)
    (q : Option Bin) (hq : allowed (j+1) t q) :
    R.base (j+1) b + extra R.labels (j+1) b t q ≤
      localBound T R.labels j a b t q := by
  have he := field_bound hp h t ht q hq
  have hn := field_bound hp h t ht none trivial
  have hl : localBound T R.labels j a b t none ≤ localBound T R.labels j a b t q := by
    have hz : four T (j+2) (spacing a b) t none = 0 := by
      unfold four
      split
      · cases bucket (spacing a b) <;> rfl
      · rfl
    unfold localBound
    rw [hz]
    exact Nat.add_le_add_left (Nat.zero_le _) _
  have h₀ := hn.trans hl
  have ht' : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht.1
  unfold labels at he h₀
  cases q with
  | none =>
    simp only [extra,labels,Nat.succ_ne_zero,ht,not_true_eq_false,or_self,ite_false,ht',Nat.add_zero]
    omega
  | some p =>
    change activeBin (j+1) t p at hq
    simp only [extra,labels,Nat.succ_ne_zero,ht,not_true_eq_false,or_self,ite_false,ht',hq,ite_true]
    omega

theorem certificate {goal : ℕ}
    (initial : ∀ b, R.base 0 b ≤ T.effort 0 b)
    (pair : ∀ j < 18, ∀ a b, 0 ≤ spacing a b → R.base (j+1) b ≤ incoming T R.labels j a b none)
    (close : ∀ j < 17, ∀ a b, 0 ≤ spacing a b → near T R.labels j a b →
      verify T R j a b = true)
    (finish : ∀ b, goal ≤ R.base 18 b) : Certificate T R.labels goal :=
  ⟨initial,pair,fun j hj a b hg hn _ ht q hq =>
    verify_sound (pair j (by omega) a b hg) (close j hj a b hg hn) _ ht q hq,finish⟩

end Raw
end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential
