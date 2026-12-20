module
public import Witsenhausen.PackedLower
@[expose] public section
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
open DP

noncomputable def vector (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ r i => Nat.lor (f i) (Nat.shiftLeft (r (Nat.add i 1)) 64)) n 0

theorem vector_step (f : ℕ → ℕ) (n : ℕ) :
    vector f (n+1) = f 0 ||| (vector (fun i => f (i+1)) n <<< 64) := by
  let v (g : ℕ → ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ r i => Nat.lor (g i) (Nat.shiftLeft (r (Nat.add i 1)) 64))
  have h (m i : ℕ) : v f m (i+1) = v (fun j => f (j+1)) m i := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      change f (i+1) ||| (v f m (i+1+1) <<< 64) =
        f (i+1) ||| (v (fun j => f (j+1)) m (i+1) <<< 64)
      rw [ih]
  change f 0 ||| (v f n (0+1) <<< 64) = f 0 ||| (v (fun j => f (j+1)) n 0 <<< 64)
  rw [h]

theorem lane_vector {f : ℕ → ℕ} {n j : ℕ} (h : ∀ i < n, f i < 2^64) (hj : j < n) :
    lane j (vector f n) = f j := by
  induction n generalizing j f with
  | zero => omega
  | succ n ih =>
    rw [vector_step, lane_lor]
    cases j with
    | zero => rw [lane_of_lt (h 0 (by omega)),lane_zero_shiftLeft64,Nat.or_zero]
    | succ j =>
      rw [lane_succ_of_lt j (h 0 (by omega)),Nat.zero_or,lane_shiftLeft64]
      exact ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega)) (by omega)

noncomputable def effortColumn (k i : ℕ) :=
  let w := min ((Grid.weightAt k i).1 / 10^102) (10^18)
  vector (fun j => w * gap j 360 ^ 2 / 160000000000) 721

theorem effortColumn_le (k i : ℕ) (a : Symbol) (ha : a ≠ overflow) :
    lane a.val (effortColumn k i) ≤ (nodeTables k).effort i a := by
  have hv : a.val < 721 := by
    have : a.val ≠ 721 := fun e => ha (Fin.ext e)
    omega
  apply le_trans _ ((charges_valid k).effort i a)
  change _ ≤ move18 k i a
  unfold effortColumn move18 distance
  rw [ite_eq_right (show a ≠ 721 from ha)]
  let w := min ((Grid.weightAt k i).1 / 10^102) (10^18)
  have hw : w * 360^2 / 160000000000 < 2^64 := by
    have : w ≤ 10^18 := min_le_right _ _
    omega
  rw [lane_vector (n:=721) _ hv]
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (min_le_left _ _))
  intro j hj
  apply lt_of_le_of_lt _ hw
  have : gap j 360 ≤ 360 := by unfold gap; omega
  exact Nat.div_le_div_right (Nat.mul_le_mul_left w (Nat.pow_le_pow_left this 2))

def cut (x j : ℕ) : ℕ := Nat.shiftRight x (Nat.mul 64 j)

theorem lane_cut (x i j : ℕ) : lane i (cut x j) = lane (j+i) x := by
  unfold lane cut
  rw [Nat.mul_add, Nat.shiftRight_add]; rfl

noncomputable def edge (n prev effort fee target : ℕ) : Bool :=
  fits n prev && fits n effort && fits n (prev+effort) &&
  Nat.ble fee (2^63-1) && below n target (prev+effort+laneRepL fee n)

theorem edge_sound {n prev effort fee target : ℕ}
    (h : edge n prev effort fee target = true) (j : ℕ) (hj : j < n) :
    lane j target ≤ lane j prev + lane j effort + fee := by
  simp only [edge,Bool.and_eq_true] at h
  have hf := Nat.le_of_ble_eq_true h.1.2
  have ht := below_sound h.2 j hj
  have hfee (i : ℕ) (hi : i ≤ j) : lane i (laneRepL fee n) = fee := by
    rw [lane_laneRepL (by omega : fee < 2^64),ite_eq_left (by omega : i < n)]
  rw [lane_add j (fun i hi => by
    have := fits_sound h.1.1.2 i (by omega)
    rw [hfee i hi]
    omega),hfee j le_rfl] at ht
  rw [lane_add j (fun i hi => by
    have := fits_sound h.1.1.1.1 i (by omega)
    have := fits_sound h.1.1.1.2 i (by omega)
    omega)] at ht
  exact ht


noncomputable def diagonal (prev effort target t fee : ℕ) : Bool :=
  let a := 203-t
  let b := t-203
  edge (721-(a+b)) (cut prev a) (cut effort b) fee (cut target b)

theorem diagonal_sound {prev effort target t fee : ℕ}
    (h : diagonal prev effort target t fee = true)
    {a b : Symbol} (ha : a ≠ overflow) (hb : b ≠ overflow) (ht : spacing a b = t) :
    lane b.val target ≤ lane a.val prev + lane b.val effort + fee := by
  unfold spacing at ht
  rw [ite_eq_right (not_or_intro ha hb)] at ht
  have haa : a.val ≠ 721 := fun e => ha (Fin.ext e)
  have hbb : b.val ≠ 721 := fun e => hb (Fin.ext e)
  let j := a.val-(203-t)
  have hj : j < 721-((203-t)+(t-203)) := by unfold j; omega
  have eq := edge_sound (n:=721-((203-t)+(t-203))) (prev:=cut prev (203-t))
    (effort:=cut effort (t-203)) (target:=cut target (t-203)) (fee:=fee) h j hj
  rw [lane_cut,lane_cut,lane_cut,show 203-t+j = a.val by unfold j; omega,
    show t-203+j = b.val by unfold j; omega] at eq
  exact eq

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Batch
