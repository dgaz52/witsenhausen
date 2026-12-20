module
public import Witsenhausen.IntegerMass
@[expose] public section

/-! Integer evaluation of mixed four-point corrections. The numerator has
degree five in the masses and the denominator degree four, so just one
mass scale survives before the final floor of each quadrature cell. -/

namespace Witsenhausen.ChainCertificate.Rational.Fixed

def mixNum (a b u v : ℕ) : ℕ :=
  let s := a+b
  u*v*(2*a*b*s + u*b*(b+2*a) + v*a*(a+2*b) + u*v*s)

def mixDen (a b u v : ℕ) : ℕ :=
  let s := a+b
  s*(s+u)*(s+v)*(s+u+v)

def mixPiece (A B C D U V : FixedMass) (j : ℕ) :=
  mixNum A.1 B.1 U.1 V.1 * (j-1)^2 /
    (mixDen C.2 D.2 U.2 V.2 * 10^215 * 512000)

private theorem num_scale (a b u v z : ℚ) :
    let A := a/z
    let B := b/z
    let U := u/z
    let V := v/z
    U*V*(2*A*B*(A+B) + U*B*(B+2*A) + V*A*(A+2*B) + U*V*(A+B)) =
      (u*v*(2*a*b*(a+b) + u*b*(b+2*a) + v*a*(a+2*b) + u*v*(a+b))) / z^5 := by
  dsimp only
  ring

private theorem den_scale (a b u v z : ℚ) :
    let s := a/z + b/z
    s*(s+u/z)*(s+v/z)*(s+u/z+v/z) =
      ((a+b)*(a+b+u)*(a+b+v)*(a+b+u+v)) / z^4 := by
  dsimp only
  ring

theorem mixNum_eq (A B U V : FixedMass) :
    (mixedNumBox (Rational.unpack A) (Rational.unpack B) (Rational.unpack U)
      (Rational.unpack V)).lo = (mixNum A.1 B.1 U.1 V.1:ℚ) / ((10:ℚ)^255)^5 := by
  dsimp only [mixedNumBox,plus,times,Rational.unpack,mixNum]
  push_cast
  exact num_scale _ _ _ _ _

theorem mixDen_eq (C D U V : FixedMass) :
    (mixedDenBox (Rational.unpack C) (Rational.unpack D) (Rational.unpack U)
      (Rational.unpack V)).hi = (mixDen C.2 D.2 U.2 V.2:ℚ) / ((10:ℚ)^255)^4 := by
  dsimp only [mixedDenBox,plus,times,Rational.unpack,mixDen]
  push_cast
  exact den_scale _ _ _ _ _

private theorem ratio_scale (a b j s t : ℚ) (hs : s ≠ 0) (ht : t ≠ 0) :
    1/80 * (a/(s*t)^5 / (b/(s*t)^4) * (j/80-1/80)^2)*s =
      a*(j-1)^2 / (b*t*512000) := by
  by_cases h : b = 0
  · rw [h]; simp
  field_simp
  ring

theorem mixPiece_eq (A B C D U V : FixedMass) (j : ℕ) (hj : 1 ≤ j) :
    mixPiece A B C D U V j =
      ⌊(1/80)*((mixedNumBox (Rational.unpack A) (Rational.unpack B) (Rational.unpack U)
        (Rational.unpack V)).lo / (mixedDenBox (Rational.unpack C) (Rational.unpack D)
        (Rational.unpack U) (Rational.unpack V)).hi * ((j:ℚ)/80-1/80)^2)*10^40⌋₊ := by
  rw [mixPiece,← Nat.floor_div_eq_div (K := ℚ),mixNum_eq,mixDen_eq,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_sub hj]
  push_cast
  rw [show (10:ℚ)^255 = 10^40*10^215 by rw [← pow_add],
    ratio_scale _ _ _ _ _ (by norm_num) (by norm_num)]
  norm_num

def mixItem (M : ℕ → ℕ → FixedMass) (i j : ℕ) (p q : DP.Bin) (n : ℕ) : ℕ :=
  let l := j+2*n-239
  let r := j+239-2*n
  mixPiece (M (i-1) (l+2)) (M i (r+2)) (M (i-1) (l-2)) (M i (r-2))
    (M (i-2) (l+2*(binEnd p).toNat+4)) (M (i+1) (r+2*(binEnd q).toNat+4)) j

private theorem bin_bounds (p : DP.Bin) : 0 ≤ binEnd p ∧ binEnd p ≤ 72 := by
  unfold binEnd
  split_ifs <;> norm_num

theorem mixItem_eq (k i j : ℕ) (p q : DP.Bin) (n : ℕ) (hj : 320 ≤ j) (hn : n < 240) :
    mixItem (mass k) i j p q n =
      let w := weights (k*(203/6400))
      ⌊(1/80)*mixedCellQ (w (i-1)) (w i) (w (i-2)) (w (i+1))
        (j/80) (binEnd p/80) (binEnd q/80) (-3/2+n/80+1/160)*10^40⌋₊ := by
  have h (s : DP.Bin) : ((binEnd s).toNat:ℚ) = binEnd s := by
    exact_mod_cast Int.toNat_of_nonneg (bin_bounds s).1
  dsimp only [mixItem,mixedCellQ]
  rw [mixPiece_eq _ _ _ _ _ _ _ (by omega)]
  simp only [mass_eq,localMass]
  push_cast [Nat.cast_sub (by omega : 239 ≤ j+2*n),Nat.cast_sub (by omega : 2*n ≤ j+239),
    Nat.cast_sub (by omega : 2 ≤ j+2*n-239),Nat.cast_sub (by omega : 2 ≤ j+239-2*n),h]
  ring_nf

def mixUsing (M : ℕ → ℕ → FixedMass) (i j : ℕ) (p q : DP.Bin) :=
  total (mixItem M i j p q) 240 / 10^28

def mixEntry (k : ℕ) := mixUsing (mass k)

theorem mixEntry_eq (k i j : ℕ) (p q : DP.Bin) (hi : 1 ≤ i) (hj : 320 ≤ j) :
    mixEntry k i j p q = mixedQ (k*(203/6400)) i j p q := by
  have h (m : ℕ) : m / 10^28 = ⌊(m:ℚ)/10^40*10^12⌋₊ := by
    rw [← Nat.floor_div_eq_div (K := ℚ)]
    push_cast
    congr 1
    ring
  rw [mixEntry,mixUsing,total_eq,h]
  dsimp only [mixedQ,mixedSumQ]
  rw [show i-1+1=i by omega,show i-1-1=i-2 by omega,show i-1+2=i+1 by omega]
  apply congrArg (fun m : ℕ => ⌊(m:ℚ)/10^40*10^12⌋₊)
  exact Finset.sum_congr rfl fun n hn => mixItem_eq k i j p q n hj (Finset.mem_range.mp hn)

theorem mixUsing_eq (k : ℕ) {M : ℕ → ℕ → FixedMass}
    (h : ∀ i < 19, ∀ v < 1108, M i v = mass k i v)
    (i j : ℕ) (p q : DP.Bin) (hi : i ≤ 17) (hj : j ≤ 720) :
    mixUsing M i j p q = mixEntry k i j p q := by
  rw [mixEntry,mixUsing,mixUsing,total_eq,total_eq]
  apply congrArg (fun m : ℕ => m / 10^28)
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have hp := bin_bounds p
  have hq := bin_bounds q
  dsimp only [mixItem]
  congr 1 <;> apply h <;> omega

theorem mixUsing_bound (k : ℕ) {M : ℕ → ℕ → FixedMass}
    (h : ∀ i < 19, ∀ v < 1108, M i v = mass k i v) (T : DP.Tables) :
    MixedEntries ((k*(203/6400):ℚ):ℝ) {T with mixed := mixUsing M} := by
  intro i hi hi' j hj hj' p q
  change (mixUsing M (i+1) j p q:ℝ)/10^12 ≤ _
  rw [mixUsing_eq k h _ _ _ _ (by omega) hj',mixEntry_eq k _ _ _ _ (by omega) hj]
  exact mixedQ_bound (k*(203/6400)) T i hi hi' j hj hj' p q

def mixGrid (k : ℕ) : Array (Array FixedMass) :=
  let G := Array.ofFn fun v : Fin 1108 => gaussian v.val
  Array.ofFn fun i : Fin 19 => G.map (product (sourceFactor k i.val))

def readMix (M : Array (Array FixedMass)) (i v : ℕ) :=
  ((M[i]?.getD #[])[v]?).getD (0,0)

theorem readMix_eq (k i : ℕ) (hi : i < 19) (v : ℕ) (hv : v < 1108) :
    readMix (mixGrid k) i v = mass k i v := by
  simp [readMix,mixGrid,mass,hi,hv]

theorem mixGrid_bound (k : ℕ) (T : DP.Tables) :
    MixedEntries ((k*(203/6400):ℚ):ℝ) {T with mixed := mixUsing (readMix (mixGrid k))} :=
  mixUsing_bound k (readMix_eq k) T

end Witsenhausen.ChainCertificate.Rational.Fixed
