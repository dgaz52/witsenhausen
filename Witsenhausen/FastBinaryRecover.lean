module
public import Witsenhausen.FastBinarySeries
@[expose] public section

/-! Reuse the same vector of moments for each of the 41 source knots. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary

def forecast (k i n : ℕ) (f : ℕ → ℕ) :=
  project (weight k (i-1)*weight 0 i) (weight k i*weight 0 (i-1)) n f

def divisor (k i n : ℕ) :=
  weight 0 (i-1)*weight 0 i*(weight k (i-1)*weight 0 i)^n

theorem divisor_pos (k i n : ℕ) (hk : k ≤ 40) (hi : i < 19) : 0 < divisor k i n := by
  have h := (weight_spec k i hk hi).1
  have g := weight_spec k (i-1) hk (by omega)
  have h0 : 0 < weight 0 (i-1) := g.1
  have h1 : 0 < weight k (i-1) := by omega
  unfold divisor
  positivity

theorem forecast_add (k i n : ℕ) (f g : ℕ → ℕ) :
    forecast k i n (fun r => f r + g r) = forecast k i n f + forecast k i n g := by
  unfold forecast project
  rw [polynomial_add,add_mul]

theorem forecast_cell (k i n v w : ℕ) (hk : k ≤ 40) (hi : i < 19)
    (hv : v < 1883) (hw : w < 1883) :
    forecast k i n (features (reference (i-1) v) (reference i w)) ≤
      (raw (mass18 k (i-1) v) (mass18 k i w)+1) * divisor k i n := by
  have g := weight_spec k (i-1) hk (by omega)
  have h := weight_spec k i hk hi
  exact project_le (reference_spec _ _ _ hk (by omega) hv) (reference_spec _ _ _ hk hi hw)
    g.1 h.1 g.2.1 h.2.2.2 n

noncomputable def duo (i j m r : ℕ) :=
  let u := 2*m+1
  let v := gap j u
  let w := j+u
  features (reference (i-1) v) (reference i w) r +
    features (reference (i-1) w) (reference i v) r

noncomputable def aggregate (i j m r : ℕ) := total (fun a => duo i j a r) m

theorem forecast_duo (k i j n m : ℕ) (hk : k ≤ 40) (hi : i < 19) (hm : m < radius j) :
    forecast k i n (duo i j m) ≤
      (pair (mass18 k (i-1)) (mass18 k i) j m + 2)*divisor k i n := by
  have hw : j + (2*m+1) < 1883 := by unfold radius at hm; split_ifs at hm <;> omega
  have hv : gap j (2*m+1) < 1883 := by unfold gap; omega
  unfold duo pair
  rw [forecast_add]
  exact (Nat.add_le_add (forecast_cell _ _ _ _ _ hk hi hv hw)
    (forecast_cell _ _ _ _ _ hk hi hw hv)).trans (le_of_eq (by ring))

theorem forecast_aggregate (k i j n m : ℕ) (hk : k ≤ 40) (hi : i < 19) (hm : m ≤ radius j) :
    forecast k i n (aggregate i j m) ≤
      (total (pair (mass18 k (i-1)) (mass18 k i) j) m + 2*m)*divisor k i n := by
  induction m with
  | zero =>
    have hz (a b r : ℕ) : polynomial a b r (fun _ => 0) = 0 := by
      induction r with
      | zero => rfl
      | succ r ih => simp [polynomial,ih]
    rw [show aggregate i j 0 = fun _ => 0 by rfl]
    simp [forecast,total,project,hz]
  | succ m ih =>
    rw [show aggregate i j (m+1) = fun r => aggregate i j m r + duo i j m r by rfl,
      forecast_add,total]
    exact (Nat.add_le_add (ih (by omega)) (forecast_duo _ _ _ _ _ hk hi hm)).trans
      (le_of_eq (by ring))

def recover (k i j n : ℕ) (f : ℕ → ℕ) :=
  (forecast k i n f / divisor k i n - 2*radius j)*scale j/(den*10^6) - 1

theorem recover_le (k i j n : ℕ) (hk : k ≤ 40) (hi : i < 19) :
    recover k i j n (aggregate i j (radius j)) ≤ binary18 (mass18 k) i j := by
  apply le_trans _ (charge_le (mass18 k) i j)
  have h := forecast_aggregate k i j n (radius j) hk hi le_rfl
  have hd := Nat.div_le_of_le_mul (by rw [mul_comm]; exact h :
    forecast k i n (aggregate i j (radius j)) ≤
      divisor k i n * (total (pair (mass18 k (i-1)) (mass18 k i) j) (radius j) + 2*radius j))
  unfold recover charge partialSum
  exact Nat.sub_le_sub_right
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le_of_le_add hd))) _

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.FastBinary
