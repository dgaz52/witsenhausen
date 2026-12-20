module
public import Witsenhausen.NamedPaths
@[expose] public section

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named
open RationalTables

def size (a : Stage) :=
  ((Finset.range (a.m+1)).sup fun j =>
    (Finset.range a.l).sup fun r => Nat.pair j r) + 1

def step (f g : ℚ → ℚ) (i : ℕ) := adaptiveStage (axis f g f i) (axis f g g i) (i+1)

theorem rect_eq {a : Stage} {s t : ℕ → Bool} (h : ∀ i < size a, s i = t i) :
    a.rect s = a.rect t := by
  funext j
  apply Fin.ext
  dsimp only [Stage.rect]
  rw [prefixVal_eq_iff]
  intro r hr
  apply h
  have h₁ := Finset.le_sup (f := fun t => Nat.pair j.val t) (Finset.mem_range.mpr hr)
  have h₂ := Finset.le_sup (f := fun u => (Finset.range a.l).sup (fun t => Nat.pair u t))
    (Finset.mem_range.mpr j.isLt)
  exact Nat.lt_succ_of_le (h₁.trans h₂)

theorem accepts_eq {f g : ℚ → ℚ} {p : ℕ} {s t : ℕ → Bool}
    (h : ∀ i < size (step f g p), s i = t i) :
    accepts f g p s = accepts f g p t := by
  have he := rect_eq h
  unfold step at he
  dsimp only [accepts,test]
  rw [he]

def length (f g : ℚ → ℚ) (l τ : ℚ) (p : ℕ) :=
  max (maxH (fun i => size (step f g i)) p) (size (adaptiveStage l τ p))

def words (f g : ℚ → ℚ) (l τ : ℚ) (p : ℕ) : List (ℕ → Bool) :=
  let L := length f g l τ p
  ((List.range (2^L)).map (natToBits L)).filter fun s =>
    decide (∀ i : Fin (p+1), accepts f g i s = true)

theorem mem_words {f g : ℚ → ℚ} {l τ : ℚ} {p : ℕ} {s : ℕ → Bool}
    (h : s ∈ words f g l τ p) : ∀ i ≤ p, accepts f g i s = true := by
  intro i hi
  exact (of_decide_eq_true (List.mem_filter.mp h).2) ⟨i,Nat.lt_succ_of_le hi⟩

theorem word_of_path {f g : ℚ → ℚ} {s : ℕ → Bool} (h : ∀ i, accepts f g i s = true)
    (l τ : ℚ) (p : ℕ) :
    ∃ t ∈ words f g l τ p, (adaptiveStage l τ p).rect t = (adaptiveStage l τ p).rect s := by
  let L := length f g l τ p
  let t := natToBits L (prefixVal L s)
  have ht : ∀ i < L, t i = s i := fun i hi => natToBits_prefixVal_eq _ _ hi
  refine ⟨t,List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨_,List.mem_range.mpr (prefixVal_lt L s),rfl⟩,decide_eq_true ?_⟩,
    rect_eq fun i hi => ht i (lt_of_lt_of_le hi (le_max_right _ _))⟩
  intro i
  have hi : size (step f g i) ≤ L :=
    (le_maxH (fun j => size (step f g j)) (Nat.le_of_lt_succ i.isLt)).trans (le_max_left _ _)
  exact (accepts_eq (fun j hj => ht j (hj.trans_le hi))).trans (h i)

theorem survivor {f g : ℚ → ℚ} {l τ : ℚ} {s : ℕ → ℕ → Bool} {t : ℕ → Bool}
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (ht : Tendsto s atTop (𝓝 t))
    (hw : ∀ n, s n ∈ words f g l τ (p n)) : ∀ i, accepts f g i t = true := by
  intro i
  have hs : ∀ᶠ n in atTop, ∀ j < size (step f g i), s n j = t j := by
    apply (eventually_all_finite (Set.finite_Iio _)).mpr
    intro j _
    exact (tendsto_pi_nhds.mp ht j).eventually (show ∀ᶠ x in 𝓝 (t j), x = t j by simp)
  obtain ⟨n,hn,he⟩ := ((tendsto_atTop.mp hp i).and hs).exists
  exact (accepts_eq he).symm.trans (mem_words (hw n) i hn)

end Witsenhausen.Numeric.Named
