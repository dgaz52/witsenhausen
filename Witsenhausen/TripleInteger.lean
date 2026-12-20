module
public import Witsenhausen.TripleMesh
public import Mathlib.Algebra.Order.Floor.Semifield
@[expose] public section

/-! Exact fixed-point arithmetic for triple-table cells. Both coefficient
floors use natural-number division. The 255 decimal places are inherited
from the two exponential enclosures and the normalizing constant. -/

namespace Witsenhausen.ChainCertificate.Rational

abbrev FixedMass := ℕ × ℕ

def packed (B : Box) : FixedMass := (digits 255 B.lo, digits 255 B.hi)

def unpack (b : FixedMass) : Box := ⟨(b.1:ℚ)/10^255,(b.2:ℚ)/10^255⟩

def FixedAt (d : ℕ) (A : Box) : Prop :=
  ∃ m n : ℕ, A = ⟨(m:ℚ)/10^d,(n:ℚ)/10^d⟩

theorem FixedAt.mul {p q : ℕ} {A B : Box} (ha : FixedAt p A) (hb : FixedAt q B) :
    FixedAt (p+q) (times A B) := by
  obtain ⟨m,n,rfl⟩ := ha
  obtain ⟨k,l,rfl⟩ := hb
  exact ⟨m*k,n*l,by simp [times,pow_add,div_mul_div_comm]⟩

theorem fixed_enclose (x : ℚ) (d : ℕ) : FixedAt 120 (enclose x d) := by
  cases d <;> rw [enclose] <;> exact ⟨_,_,rfl⟩

theorem fixed_normal (x : ℚ) : FixedAt 135 (normal x) := by
  have h : FixedAt 15 ⟨0.398942280401432,0.398942280401433⟩ :=
    ⟨398942280401432,398942280401433,by norm_num⟩
  exact h.mul (fixed_enclose _ _)

theorem unpack_packed {A : Box} (h : FixedAt 255 A) : unpack (packed A) = A := by
  obtain ⟨m,n,rfl⟩ := h
  simp [unpack,packed,digits]

def intMesh (W : Box) := (massMesh W).map packed

def intRead (M : Array FixedMass) (i : ℤ) : FixedMass :=
  M[i.natAbs]?.getD (0,0)

theorem intRead_eq {W : Box} (hw : FixedAt 120 W) (i : ℤ) (hi : i.natAbs < 719) :
    unpack (intRead (intMesh W) i) = meshRead (massMesh W) i := by
  have h : intRead (intMesh W) i = packed (meshRead (massMesh W) i) := by
    simp [intRead,intMesh,meshRead,massMesh,normalMesh,hi]
  rw [h,meshRead_eq W i hi]
  exact unpack_packed (hw.mul (fixed_normal _))

def intCell (U A B : FixedMass) : ℕ × ℕ :=
  let c := (U.1 * B.1) / ((U.2 + A.2 + B.2) * 10^215)
  (c * B.1 / (A.2 + B.2), c)

private theorem cross_algebra (a b c d e t s : ℚ) (ht : t ≠ 0) (hs : s ≠ 0) :
    ((a/(t*s)) * (b/(t*s)) / (c/(t*s) + d/(t*s) + e/(t*s))) * s =
      (a*b)/((c+d+e)*t) := by
  rw [← add_div,← add_div]
  by_cases h : c + d + e = 0
  · rw [h]; simp
  field_simp

private theorem square_algebra (a b c d s t : ℚ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (a/s * (b/t / (c/t + d/t))) * s = (a*b)/(c+d) := by
  rw [← add_div]
  by_cases h : c + d = 0
  · rw [h]; simp
  field_simp

theorem intCell_eq (U A B : FixedMass) :
    let V := unpack U
    let X := unpack A
    let Y := unpack B
    let c := digits 40 (ratio V X Y)
    intCell U A B = (digits 40 ((c:ℚ)/10^40 * (Y.lo / (plus X Y).hi)), c) := by
  have h : digits 40 (ratio (unpack U) (unpack A) (unpack B)) =
      (U.1 * B.1) / ((U.2 + A.2 + B.2) * 10^215) := by
    rw [← Nat.floor_div_eq_div (K := ℚ)]
    dsimp only [digits,ratio,unpack,times,plus]
    push_cast
    rw [show (10:ℚ)^255 = 10^215 * 10^40 by rw [← pow_add],cross_algebra]
    all_goals norm_num
  dsimp only [intCell]
  rw [h]
  congr 1
  rw [← Nat.floor_div_eq_div (K := ℚ) (_ * B.1)]
  dsimp only [digits,unpack,plus]
  push_cast
  rw [square_algebra _ _ _ _ _ _ (by norm_num) (by norm_num)]

def intSum (U A B : Array FixedMass) (g t : ℕ) : ℕ × ℕ :=
  let x : ℚ := t/80
  ∑ j ∈ Finset.range (countQ x),
    let i := meshIndex x j
    intCell (intRead U (i+g)) (intRead A i) (intRead B (i-t))

theorem intSum_eq {U A B : Box} (hu : FixedAt 120 U) (ha : FixedAt 120 A)
    (hb : FixedAt 120 B) (g t : ℕ) (hg : g ≤ 140) (ht : t ≤ 720) :
    intSum (intMesh U) (intMesh A) (intMesh B) g t =
      fusedSum (massMesh U) (massMesh A) (massMesh B) g t := by
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1,h2,h3⟩ := mesh_bounds g t j hg ht (Finset.mem_range.mp hj)
  dsimp only
  rw [intCell_eq,intRead_eq hu _ h1,intRead_eq ha _ h2,intRead_eq hb _ h3]
  rfl

def intTriple (U A B : Array FixedMass) (g t : ℕ) : ℚ :=
  let x : ℚ := t/80
  let z : ℚ := g/80
  if activeQ x z then
    let s := intSum U A B g t
    (squareFactorQ x * scaleSum x z s.1 +
      crossFactorQ x z * scaleSum x z s.2) / divisorQ x z
  else 0

theorem intTriple_eq {U A B : Box} (hu : FixedAt 120 U) (ha : FixedAt 120 A)
    (hb : FixedAt 120 B) (g t : ℕ) (hg : g ≤ 140) (ht : t ≤ 720) :
    intTriple (intMesh U) (intMesh A) (intMesh B) g t =
      tripleQ squareQ crossQ U A B (t/80) (g/80) := by
  rw [← fusedTriple_eq U A B g t hg ht]
  dsimp only [intTriple,fusedTriple]
  rw [intSum_eq hu ha hb g t hg ht]

def intHistory (r : ℚ) : Array (Array FixedMass) :=
  Array.ofFn fun i : Fin 19 => intMesh (weights r i.val)

def intAt (M : Array (Array FixedMass)) (i : ℕ) := M[i]?.getD #[]

theorem intAt_eq (r : ℚ) (i : ℕ) (hi : i < 19) :
    intAt (intHistory r) i = intMesh (weights r i) := by
  simp [intHistory,intAt,hi]

def intEntry (U A B : Array FixedMass) (g t : ℕ) :=
  ⌊max 0 (intTriple U A B g t) * 10^12⌋₊

def intLeft (M : Array (Array FixedMass)) (i : ℕ) :=
  intEntry (intAt M (i-2)) (intAt M (i-1)) (intAt M i)

def intRight (M : Array (Array FixedMass)) (i : ℕ) :=
  intEntry (intAt M i) (intAt M (i-1)) (intAt M (i-2))

theorem intEntries (r : ℚ) (T : DP.Tables) :
    TripleEntries r {T with left := intLeft (intHistory r), right := intRight (intHistory r)} := by
  intro i hi hi' g hg t ht
  have h := tripleQ_bound squareQ crossQ squareQ_le crossQ_le r T i hi hi' g hg t ht
  have hw (j : ℕ) : FixedAt 120 (weights r j) := fixed_enclose _ _
  simp only [intLeft,intRight,intEntry,intAt_eq r _ (by omega : i+1-2 < 19),
    intAt_eq r _ (by omega : i+1-1 < 19),intAt_eq r _ (by omega : i+1 < 19),
    intTriple_eq (hw _) (hw _) (hw _) g t hg ht]
  exact h

end Witsenhausen.ChainCertificate.Rational
