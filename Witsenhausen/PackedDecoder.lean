module
public import Witsenhausen.PackedRows
@[expose] public section

namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Packed

/-! Each decoder moment is an integer quotient. The numerator uses
signed base expansions of weighted endpoint powers shared over all
401 moment orders. -/

def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => sumZ f k + f k

theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ,ih,Finset.sum_range_succ]

def sumBins (i : ℕ) (f : ℤ → ℤ) :=
  sumZ (fun n =>
    let j := (n:ℤ)-400
    if |offset i j| ≤ 160 then f j else 0) 800

theorem sumBins_eq (i : ℕ) (hi : i < 14) (f : ℤ → ℤ) :
    sumBins i f = ∑ j ∈ selectedBins i, f j := by
  rw [sumBins,sumZ_eq,selectedBins,Finset.sum_filter]
  refine Finset.sum_bij' (fun n _ => (n:ℤ)-400) (fun j _ => (j+400).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [binIndex,Finset.mem_Icc]
    omega
  · intro j hj
    rw [binIndex,Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro n _
    omega
  · intro j hj
    rw [binIndex,Finset.mem_Icc] at hj
    omega
  · intro n _
    dsimp only
    congr 1
    apply propext
    rw [← (ctr_eq i hi).1]
    generalize (n:ℤ)-400 = j
    unfold offset
    exact_mod_cast Iff.rfl

def block (i r k : ℕ) (a : ℤ) :=
  sumBins i fun j => (row i j).coeff r k * powers (offset i j+a)

def delta (i r k p : ℕ) :=
  read (block i r k 1) p - read (block i r k (-1)) p

theorem read_block (i r k p : ℕ) (a : ℤ) (hi : i < 14) (hr : r ≤ 2)
    (hk : k ≤ 6) (hp : p ≤ 407) (ha : |a| ≤ 1) :
    read (block i r k a) p =
      ∑ j ∈ selectedBins i, (row i j).coeff r k * (offset i j+a)^p := by
  rw [block,sumBins_eq i hi]
  apply read_aggregate (selectedBins i) (fun j => (row i j).coeff r k)
    (fun j => offset i j+a) _ _ _ p hp
  · exact (Finset.card_filter_le _ _).trans (bin_count.le.trans (by decide))
  · exact fun j hj => coeff_bound _ (row_small i hi j hj) r k hr hk
  · intro j hj
    exact (abs_add_le _ _).trans ((add_le_add (offset_bound i hi j hj) ha).trans (by decide))

theorem delta_eq (i r k p : ℕ) (hi : i < 14) (hr : r ≤ 2)
    (hk : k ≤ 6) (hp : p ≤ 407) :
    delta i r k p =
      ∑ j ∈ selectedBins i, (row i j).coeff r k *
        ((offset i j+1)^p-(offset i j-1)^p) := by
  rw [delta,read_block _ _ _ _ _ hi hr hk hp (by decide),
    read_block _ _ _ _ _ hi hr hk hp (by decide),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_sub,sub_eq_add_neg (offset i j)]

def decoderDen : ℕ := (16*10^42)^2 * 16^407 * Nat.factorial 407

def multiplier (p : ℕ) := 16^(407-p) * (Nat.factorial 407 / p)

def decoderNum (i r m : ℕ) : ℤ :=
  sumZ (fun k => delta i r k (m+k+1) * (multiplier (m+k+1):ℤ)) (3*r+1)

private theorem scaling (p : ℕ) (hp : 0 < p) (hu : p ≤ 407) :
    (multiplier p:ℚ) / decoderDen =
      (1:ℚ) / ((Q:ℚ)^2 * 16^p * p) := by
  have he : (Q:ℚ) = ((16*10^42:ℕ):ℚ) := by unfold Q; push_cast; rfl
  have hm : multiplier p * ((16*10^42)^2 * 16^p * p) = decoderDen := by
    unfold multiplier decoderDen
    have hf := Nat.div_mul_cancel (Nat.dvd_factorial hp hu)
    calc
      _ = (16*10^42)^2 * (16^(407-p)*16^p) * ((Nat.factorial 407 / p)*p) := by ring
      _ = _ := by rw [hf,← pow_add,Nat.sub_add_cancel hu]
  rw [he,div_eq_div_iff (by unfold decoderDen; positivity) (by positivity),one_mul]
  exact_mod_cast hm

private theorem term_eq (i r m k : ℕ) (j : ℤ) (hi : i < 14) (hr : r ≤ 2)
    (hk : k ≤ 6) (hp : m+k+1 ≤ 407) :
    (residual i j).coeff r k * powerBand (lower j-center i/16) (upper j-center i/16) (m+k) =
      (((row i j).coeff r k * ((offset i j+1)^(m+k+1) -
        (offset i j-1)^(m+k+1)):ℤ):ℚ) * (multiplier (m+k+1):ℚ) / decoderDen := by
  have h₁ : lower j-center i/16 = ((offset i j-1:ℤ):ℚ)/16 := by
    unfold lower offset
    rw [← (ctr_eq i hi).1]
    push_cast
    ring
  have h₂ : upper j-center i/16 = ((offset i j+1:ℤ):ℚ)/16 := by
    unfold upper offset
    rw [← (ctr_eq i hi).1]
    push_cast
    ring
  rw [← row_eq i hi j,ZRow.coeff_eq _ _ _ hr hk,h₁,h₂,mul_div_assoc _ (multiplier (m+k+1):ℚ),scaling _ (by omega) hp,
    powerBand,div_pow,div_pow]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem decoder_eq (i : ℕ) (hi : i < 14) (r : ℕ) (hr : r < 3) (m : ℕ) (hm : m < 401) :
    decoderMoment i r m = (decoderNum i r m:ℚ)/decoderDen := by
  rw [decoderMoment_closed i r m (by omega),closedDecoder,decoderNum,sumZ_eq,
    Int.cast_sum,Finset.sum_div]
  unfold closedBin
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [delta_eq _ _ _ _ hi (by omega) (by omega) (by omega),
    Finset.sum_mul,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul,Int.cast_natCast]
  exact term_eq i r m k j hi (by omega) (by omega) (by omega)

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Packed
