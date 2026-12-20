module
public import Witsenhausen.FastBinary
public import Witsenhausen.PackedEdges
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
open Batch

/-- A zero lane omits a summand. Each positive lane carries a certified
lower mass, with an upper mass at most 2048 larger. -/
def covers (a : ℕ) (m : ℕ → FixedMass) : Prop :=
  ∀ v < 1210, lane v a = 0 ∨
    (lane v a ≤ (m v).1 ∧ 0 < (m v).2 ∧ (m v).2 ≤ lane v a + 2048)

def lowerCell (x y : ℕ) : ℕ := Nat.div (Nat.mul x y) (Nat.add (Nat.add x y) 4096)

theorem lowerCell_le {a b : ℕ} {A C : ℕ → FixedMass}
    (ha : covers a A) (hb : covers b C) (v w : ℕ) (hv : v < 1210) (hw : w < 1210) :
    lowerCell (lane v a) (lane w b) ≤ raw (A v) (C w) := by
  change lane v a * lane w b / (lane v a + lane w b + 4096) ≤ _
  rcases ha v hv with h|⟨ha,hp,ha'⟩
  · simp [h]
  rcases hb w hw with h|⟨hb,_,hb'⟩
  · simp [h]
  exact (Nat.div_le_div_right (Nat.mul_le_mul ha hb)).trans
    (Nat.div_le_div_left (by omega : (A v).2 + (C w).2 ≤ lane v a + lane w b + 4096) (by omega))

def packedPair (a b j n : ℕ) :=
  let u := Nat.add (Nat.mul 2 n) 1
  let v := Nat.add (Nat.sub j u) (Nat.sub u j)
  let w := Nat.add j u
  Nat.add (lowerCell (lane v a) (lane w b)) (lowerCell (lane w a) (lane v b))

noncomputable def packedTotal (a b j n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun r acc => Nat.add acc (packedPair a b j r)) n

noncomputable def packed (a b j : ℕ) :=
  packedTotal a b j (radius j) * scale j / (den * 10^6) - 1

theorem packedTotal_le {a b : ℕ} {A C : ℕ → FixedMass}
    (ha : covers a A) (hb : covers b C) (j n : ℕ) (hn : n ≤ radius j) :
    packedTotal a b j n ≤ total (pair A C j) n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change packedTotal a b j n + packedPair a b j n ≤ total (pair A C j) (n+1)
    rw [total]
    have hw : j + (2*n+1) < 1210 := by
      unfold radius at hn
      split_ifs at hn <;> omega
    have hv : gap j (2*n+1) < 1210 := by unfold gap; omega
    exact Nat.add_le_add (ih (by omega))
      (Nat.add_le_add (lowerCell_le ha hb _ _ hv hw) (lowerCell_le ha hb _ _ hw hv))

theorem packed_le {a b : ℕ} {M : ℕ → ℕ → FixedMass} {i : ℕ}
    (ha : covers a (M (i-1))) (hb : covers b (M i)) (j : ℕ) :
    packed a b j ≤ binary18 M i j := by
  apply le_trans _ (charge_le M i j)
  exact Nat.sub_le_sub_right
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ (packedTotal_le ha hb j _ le_rfl))) _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
