module
public import Witsenhausen.IntegerCache
public import Witsenhausen.MixedInteger
@[expose] public section

/-! Full nonzero interaction entries at the central knot, in trillionths. -/
namespace Witsenhausen.ChainCertificate.Rational.Fixed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem mixed_example : mixedQ (node 0) 9 400 0 0 = 13672866719 := by
  rw [node,← mixEntry_eq 0 9 400 0 0 (by decide) (by decide)]
  decide +kernel

def totalPair (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => totalPair f n + f n

theorem totalPair_eq (f : ℕ → ℕ × ℕ) (n : ℕ) :
    totalPair f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [totalPair]
  | succ n ih => rw [totalPair,ih,Finset.sum_range_succ]

def rawSum (k u a b g t : ℕ) :=
  let x : ℚ := t/80
  totalPair (fun n =>
    let i := meshIndex x n
    intCell (mass k u (2*(i+g).natAbs)) (mass k a (2*i.natAbs)) (mass k b (2*(i-t).natAbs)))
    (countQ x)

theorem rawSum_eq (k u a b g t : ℕ) (hg : g ≤ 140) (ht : t ≤ 720) :
    rawSum k u a b g t =
      intSum (intMesh (weights (node k) u)) (intMesh (weights (node k) a))
        (intMesh (weights (node k) b)) g t := by
  rw [rawSum,totalPair_eq]
  have h (l : ℕ) (i : ℤ) (hi : i.natAbs < 719) :
      intRead (intMesh (weights (node k) l)) i = mass k l (2*i.natAbs) := by
    rw [node,← integer_mesh]
    simp [intRead,hi]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1,h2,h3⟩ := mesh_bounds g t j hg ht (Finset.mem_range.mp hj)
  dsimp only
  rw [h _ _ h1,h _ _ h2,h _ _ h3]

def rawEntry (k u a b g t : ℕ) :=
  let x : ℚ := t/80
  let z : ℚ := g/80
  let w := if activeQ x z then
    let s := rawSum k u a b g t
    (squareFactorQ x * scaleSum x z s.1 +
      crossFactorQ x z * scaleSum x z s.2) / divisorQ x z
    else 0
  ⌊max 0 w * 10^12⌋₊

theorem rawEntry_eq (k u a b g t : ℕ) (hg : g ≤ 140) (ht : t ≤ 720) :
    rawEntry k u a b g t =
      ⌊max 0 (tripleQ squareQ crossQ (weights (node k) u) (weights (node k) a)
        (weights (node k) b) (t/80) (g/80)) * 10^12⌋₊ := by
  have h (i : ℕ) : FixedAt 120 (weights (node k) i) := fixed_enclose _ _
  rw [← intTriple_eq (h u) (h a) (h b) g t hg ht]
  dsimp only [intTriple,rawEntry]
  rw [rawSum_eq k u a b g t hg ht]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem left_example : leftQ squareQ crossQ (node 0) 9 7 400 = 54702760059 := by
  rw [leftQ,← rawEntry_eq 0 (9-2) (9-1) 9 7 400 (by decide) (by decide)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem right_example : rightQ squareQ crossQ (node 0) 9 7 400 = 63007021632 := by
  rw [rightQ,← rawEntry_eq 0 9 (9-1) (9-2) 7 400 (by decide) (by decide)]
  decide +kernel

end Witsenhausen.ChainCertificate.Rational.Fixed
