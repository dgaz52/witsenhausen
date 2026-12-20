module
public import Witsenhausen.SmallBinary
public import Witsenhausen.InteractionExamples
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small

def sum18 (M : ℕ → ℕ → FixedMass) (u a b g t : ℕ) :=
  let x : ℚ := t/80
  totalPair (fun n =>
    let i := meshIndex x n
    cell (M u (2*(i+g).natAbs)) (M a (2*i.natAbs)) (M b (2*(i-t).natAbs)))
    (countQ x)

theorem sums_le {f h : ℕ → ℕ × ℕ}
    (hp : ∀ i, (f i).1 * B ≤ (h i).1 ∧ (f i).2 * B ≤ (h i).2) (n : ℕ) :
    (totalPair f n).1 * B ≤ (totalPair h n).1 ∧ (totalPair f n).2 * B ≤ (totalPair h n).2 := by
  induction n with
  | zero => simp [totalPair]
  | succ n ih =>
    simp only [totalPair,Prod.fst_add,Prod.snd_add,add_mul]
    exact ⟨Nat.add_le_add ih.1 (hp n).1,Nat.add_le_add ih.2 (hp n).2⟩

theorem sum18_le (k u a b g t : ℕ) :
    (sum18 (mass18 k) u a b g t).1 * B ≤ (rawSum k u a b g t).1 ∧
    (sum18 (mass18 k) u a b g t).2 * B ≤ (rawSum k u a b g t).2 := by
  unfold sum18 rawSum
  apply sums_le
  intro i
  exact cell_le (mass18_valid _ _ _) (mass18_valid _ _ _) (mass18_valid _ _ _) (mass_pos _ _ _)

def triple18 (M : ℕ → ℕ → FixedMass) (u a b g t : ℕ) :=
  let x : ℚ := t/80
  let z : ℚ := g/80
  let w := if activeQ x z then
    let s := sum18 M u a b g t
    (squareFactorQ x * scaleSum x z (s.1 * B) +
      crossFactorQ x z * scaleSum x z (s.2 * B)) / divisorQ x z
    else 0
  ⌊max 0 w * 10^12⌋₊

theorem triple18_le (k u a b g t : ℕ) (hg : g ≤ 140) (ht : t ≤ 720) :
    triple18 (mass18 k) u a b g t ≤ rawEntry k u a b g t := by
  let x : ℚ := t/80
  let z : ℚ := g/80
  have hx : (0:ℚ) ≤ x := by unfold x; positivity
  have hz : (0:ℚ) ≤ z := by unfold z; positivity
  have ht' : x ≤ 9 := by unfold x; linarith [show (t:ℚ) ≤ 720 by exact_mod_cast ht]
  have hg' : z ≤ 7/4 := by unfold z; linarith [show (g:ℚ) ≤ 140 by exact_mod_cast hg]
  have hc : 0 ≤ 1-curvatureQ x z*(1/20)^2/24 := by
    unfold curvatureQ
    nlinarith [pow_le_pow_left₀ hx ht' 2,pow_le_pow_left₀ (add_nonneg hx hz) (add_le_add ht' hg') 2]
  have h (m n : ℕ) (h : m ≤ n) : scaleSum x z m ≤ scaleSum x z n := by
    unfold scaleSum
    gcongr
  have hd : 0 ≤ divisorQ x z := by unfold divisorQ; positivity
  have hs : 0 ≤ squareFactorQ x := by unfold squareFactorQ; split <;> positivity
  have hf : 0 ≤ crossFactorQ x z := by unfold crossFactorQ; split <;> positivity
  obtain ⟨h1,h2⟩ := sum18_le k u a b g t
  dsimp only [triple18,rawEntry]
  split
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (h _ _ h1) hs)
        (mul_le_mul_of_nonneg_left (h _ _ h2) hf)) hd)) (by norm_num))
  · exact le_rfl

end Witsenhausen.ChainCertificate.Rational.Fixed.Small
