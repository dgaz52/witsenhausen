module
public import Witsenhausen.RationalBenchmark
@[expose] public section

/-! Shared Gaussian mesh and simultaneous evaluation of both triple contributions.
All indices are signed multiples of 1/80, and evenness reduces the lookup table
to 719 nonnegative abscissae. -/

namespace Witsenhausen.ChainCertificate.Rational

def normalMesh : Array Box :=
  Array.ofFn fun i : Fin 719 => normal (i.val / 80)

def massMesh (W : Box) : Array Box := normalMesh.map (times W)

def meshRead (M : Array Box) (i : ℤ) : Box :=
  M[i.natAbs]?.getD ⟨0,0⟩

theorem meshRead_eq (W : Box) (i : ℤ) (hi : i.natAbs < 719) :
    meshRead (massMesh W) i = localMass W (i / 80) := by
  simp [meshRead,massMesh,normalMesh,hi,localMass,normal,div_pow,sq_abs]

def meshIndex (x : ℚ) (j : ℕ) : ℤ :=
  (if 2 ≤ x then 0 else -320) + 4 * (j : ℤ) + 2

theorem meshIndex_eq (x : ℚ) (j : ℕ) :
    (meshIndex x j : ℚ) / 80 = loQ x + j / 20 + 1 / 40 := by
  unfold meshIndex loQ
  split <;> push_cast <;> ring

theorem mesh_bounds (g t j : ℕ) (hg : g ≤ 140) (ht : t ≤ 720)
    (hj : j < countQ (t / 80)) :
    let i := meshIndex (t / 80) j
    (i + g).natAbs < 719 ∧ i.natAbs < 719 ∧ (i - t).natAbs < 719 := by
  dsimp only [meshIndex,countQ] at *
  split_ifs at * with h
  · omega
  · have ht' : t < 160 := by exact_mod_cast (show (t:ℚ) < 160 by linarith)
    omega

def fusedCell (U A B : Array Box) (g t : ℕ) (i : ℤ) : ℕ × ℕ :=
  let V := meshRead U (i + g)
  let X := meshRead A i
  let Y := meshRead B (i - t)
  let c := digits 40 (ratio V X Y)
  (digits 40 ((c:ℚ)/10^40 * (Y.lo / (plus X Y).hi)), c)

theorem fusedCell_eq (U A B : Box) (g t j : ℕ) (hg : g ≤ 140) (ht : t ≤ 720)
    (hj : j < countQ (t / 80)) :
    let x : ℚ := t/80
    let z : ℚ := g/80
    let y := loQ x + j/20 + 1/40
    let c := fusedCell (massMesh U) (massMesh A) (massMesh B) g t (meshIndex x j)
    (c.1:ℚ)/10^40 = squareQ U A B y x z ∧ (c.2:ℚ)/10^40 = crossQ U A B y x z := by
  obtain ⟨hu,ha,hb⟩ := mesh_bounds g t j hg ht hj
  dsimp only [fusedCell]
  rw [meshRead_eq _ _ hu,meshRead_eq _ _ ha,meshRead_eq _ _ hb,
    Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,add_div,sub_div,meshIndex_eq]
  exact ⟨rfl,rfl⟩

def fusedSum (U A B : Array Box) (g t : ℕ) : ℕ × ℕ :=
  let x : ℚ := t/80
  ∑ j ∈ Finset.range (countQ x), fusedCell U A B g t (meshIndex x j)

def scaleSum (x z : ℚ) (n : ℕ) : ℚ :=
  (1/20)*((n:ℚ)/10^40)*(1-curvatureQ x z*(1/20)^2/24)

theorem scaleSum_eq (x z : ℚ) (f : ℚ → ℚ) (c : ℕ → ℕ)
    (h : ∀ j < countQ x, (c j:ℚ)/10^40 = f (loQ x + j/20 + 1/40)) :
    scaleSum x z (∑ j ∈ Finset.range (countQ x), c j) = sumQ f x z := by
  rw [scaleSum,Nat.cast_sum,Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

def fusedTriple (U A B : Array Box) (g t : ℕ) : ℚ :=
  let x : ℚ := t/80
  let z : ℚ := g/80
  if activeQ x z then
    let s := fusedSum U A B g t
    (squareFactorQ x * scaleSum x z s.1 +
      crossFactorQ x z * scaleSum x z s.2) / divisorQ x z
  else 0

theorem fusedTriple_eq (U A B : Box) (g t : ℕ) (hg : g ≤ 140) (ht : t ≤ 720) :
    fusedTriple (massMesh U) (massMesh A) (massMesh B) g t =
      tripleQ squareQ crossQ U A B (t/80) (g/80) := by
  dsimp only [fusedTriple,tripleQ,fusedSum]
  rw [Prod.fst_sum,Prod.snd_sum]
  rw [scaleSum_eq _ _ (fun y => squareQ U A B y (t/80) (g/80)) _
        (fun j hj => (fusedCell_eq U A B g t j hg ht hj).1),
      scaleSum_eq _ _ (fun y => crossQ U A B y (t/80) (g/80)) _
        (fun j hj => (fusedCell_eq U A B g t j hg ht hj).2)]

def history (r : ℚ) : Array (Array Box) :=
  Array.ofFn fun i : Fin 19 => massMesh (weights r i.val)

def rowAt (M : Array (Array Box)) (i : ℕ) := M[i]?.getD #[]

theorem rowAt_eq (r : ℚ) (i : ℕ) (hi : i < 19) :
    rowAt (history r) i = massMesh (weights r i) := by
  simp [history,rowAt,hi]

def meshEntry (U A B : Array Box) (g t : ℕ) :=
  ⌊max 0 (fusedTriple U A B g t) * 10^12⌋₊

def meshLeft (M : Array (Array Box)) (i : ℕ) :=
  meshEntry (rowAt M (i-2)) (rowAt M (i-1)) (rowAt M i)

def meshRight (M : Array (Array Box)) (i : ℕ) :=
  meshEntry (rowAt M i) (rowAt M (i-1)) (rowAt M (i-2))

theorem meshEntries (r : ℚ) (T : DP.Tables) :
    TripleEntries r {T with left := meshLeft (history r), right := meshRight (history r)} := by
  intro i hi hi' g hg t ht
  have h := tripleQ_bound squareQ crossQ squareQ_le crossQ_le r T i hi hi' g hg t ht
  simp only [meshLeft,meshRight,meshEntry,rowAt_eq r _ (by omega : i+1-2 < 19),
    rowAt_eq r _ (by omega : i+1-1 < 19),rowAt_eq r _ (by omega : i+1 < 19),
    fusedTriple_eq _ _ _ g t hg ht]
  exact h

end Witsenhausen.ChainCertificate.Rational
