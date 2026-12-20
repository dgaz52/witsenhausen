module

public import Witsenhausen.PrunedDP

@[expose] public section

/-! A lower certificate with a hard cap on predecessor probes.
When the scan exhausts its budget, use the smaller of the incumbent
and the first unexamined base. This is a lower bound even when an
unexamined transition would improve the incumbent. -/
namespace Witsenhausen.ChainCertificate.DP.Capped
open Cached Pruned

def limited (v : Row) (f : Symbol → ℕ) : ℕ → List Symbol → ℕ → ℕ
  | _, [], x => x
  | 0, a::_, x => min x (v a).base
  | k+1, a::l, x =>
    if x ≤ (v a).base then x else limited v f k l (min x (f a))

theorem limited_le (v : Row) (f : Symbol → ℕ) (hf : ∀ i, (v i).base ≤ f i)
    (k : ℕ) (l : List Symbol) (hl : Sorted v l) (x : ℕ) :
    limited v f k l x ≤ scanMin v f l x := by
  induction k generalizing l x with
  | zero =>
    cases l with
    | nil => simp [limited,scanMin]
    | cons a l =>
      rw [limited,scan_spec v f hf _ hl]
      refine ⟨min_le_left _ _,fun i hi => (min_le_right _ _).trans ?_⟩
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hf _
      · exact ((List.pairwise_cons.mp hl).1 i hi).trans (hf _)
  | succ k ih =>
    cases l with
    | nil => simp [limited,scanMin]
    | cons a l =>
      rw [limited,scanMin]
      split
      · exact le_rfl
      · exact ih l (List.pairwise_cons.mp hl).2 _

theorem limited_exact (v : Row) (f : Symbol → ℕ) (k : ℕ) (l : List Symbol) (x : ℕ)
    (hk : inspect v f l x ≤ k) :
    limited v f k l x = scanMin v f l x := by
  induction l generalizing k x with
  | nil => cases k <;> rfl
  | cons a l ih =>
    rw [inspect] at hk
    rw [scanMin]
    split
    · rename_i h
      cases k <;> simp [limited,h]
    · rename_i h
      rw [ite_eq_right h] at hk
      cases k with
      | zero => omega
      | succ k =>
        rw [limited,ite_eq_right h]
        exact ih _ _ (by omega)

def lowerAt (k : ℕ) (T : Tables) (j : ℕ) (v : Row) (b c w : Symbol) (l : List Symbol) :=
  if active j (spacing w b) (spacing b c) then
    limited v (candidate T j v b c) k l (v overflow).base
  else (v w).base

theorem lowerAt_le (k : ℕ) (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) :
    lowerAt k T j v b c (best v) (ranked v b) ≤ low T j v b c := by
  rw [← minimum_eq]
  unfold lowerAt minimumAt
  split
  · exact limited_le v _ (candidate_ge _ _ _ _ _) k _ (ranked_sorted v b) _
  · exact le_rfl

def updateAt (k : ℕ) (T : Tables) (j : ℕ) (v : Row) (b c w : Symbol) (l : List Symbol) : Entry :=
  let m := lowerAt k T j v b c w l
  let x := m + common T j b c
  if special j (spacing w b) (spacing b c) then
    ⟨x,Vector.ofFn fun q =>
      limited v (corrected T j v b c (some q)) k l (v overflow).base - m⟩
  else plain x

theorem update_le (k : ℕ) (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) (q : Option Bin) :
    read (unpack (updateAt k T j v b c (best v) (ranked v b))) q ≤ read (step T j v b c) q := by
  have hm := lowerAt_le k T j v b c
  dsimp only [updateAt]
  split
  · rename_i hs
    cases q with
    | none => simp only [read,unpack,step,Nat.add_zero]; exact Nat.add_le_add_right hm _
    | some q =>
      have he := limited_le v (corrected T j v b c (some q))
        (fun i => (candidate_ge T j v b c i).trans (Nat.le_add_right _ _)) k _
        (ranked_sorted v b) (v overflow).base
      rw [scan_least v b (regular (special_active hs)) (corrected T j v b c (some q))
        (fun i => (candidate_ge T j v b c i).trans (Nat.le_add_right _ _))
        (overflow_zero _ _ _ _ _ _)] at he
      rw [special_exact T j v b c q hs]
      simp only [read,unpack,Vector.getElem_ofFn,Fin.eta]
      have := correction_nonneg T j v b c (some q)
      omega
  · rename_i hs
    cases q <;> simp only [read,unpack_plain,step,ite_eq_right hs,Nat.add_zero] <;>
      exact Nat.add_le_add_right hm _

def move (k : ℕ) (T : Tables) (j : ℕ) (m : Matrix) : Matrix :=
  let wins := summary m
  let lists := Vector.ofFn fun b => ranked (view m b) b
  Vector.ofFn fun c => Vector.ofFn fun b =>
    if spacing b c < 0 then plain sentinel
    else updateAt k T j (view m b) b c wins[b.val] lists[b.val]

def run (k : ℕ) (T : Tables) (n : ℕ) :=
  (List.range n).foldl (fun m j => move k T (j+1) m) (initial T)

theorem move_le (k : ℕ) (T : Tables) (j : ℕ) (a b c : Symbol)
    (ha : 0 ≤ spacing a b) (hb : 0 ≤ spacing b c) (q : Option Bin) :
    let v := view (run k T j) b
    read (view (run k T (j+1)) c b) q ≤ corrected T (j+1) v b c q a + common T (j+1) b c := by
  intro v
  have hr : run k T (j+1) = move k T (j+1) (run k T j) := by
    simp [run,List.range_succ]
  rw [hr]
  apply le_trans _ (transition_le T (j+1) v b c a q ha)
  change read (unpack (move k T (j+1) (run k T j))[c.val][b.val]) q ≤ _
  simp only [move,Vector.getElem_ofFn,Fin.eta,ite_eq_right (not_lt.mpr hb),summary_eq]
  exact update_le _ _ _ _ _ _ _

theorem partial_le (k : ℕ) (T : Tables) (s : ℕ → Symbol) (n : ℕ)
    (hs : ∀ j < n, 0 ≤ spacing (s j) (s (j+1))) :
    read (view (run k T n) (s n) (prev s n)) (future s n) ≤ pathCost T s n := by
  induction n with
  | zero =>
    change read (view (initial T) (s 0) (prev s 0)) (future s 0) ≤ _
    rw [initial_eq]
    exact DP.prefix_le T s 0 hs
  | succ j ih =>
    have ha : 0 ≤ spacing (prev s j) (s j) := by
      cases j with
      | zero => simp [prev,spacing]
      | succ i => exact hs i (by omega)
    have h₀ := ih (fun i hi => hs i (by omega))
    rw [prev]
    refine (move_le k T j (prev s j) (s j) (s (j+1)) ha (hs j (by omega))
      (future s (j+1))).trans ?_
    unfold corrected candidate
    rw [future_four]
    unfold pathCost at h₀ ⊢
    unfold future at h₀
    rw [Finset.sum_range_succ]
    simp only [localCost] at h₀ ⊢
    omega

def compute (k : ℕ) (T : Tables) := finish (run k T 18)

theorem compute_le (k : ℕ) (T : Tables) (s : ℕ → Symbol)
    (hs : ∀ j < 18, 0 ≤ spacing (s j) (s (j+1))) :
    compute k T ≤ pathCost T s 18 := by
  have he := partial_le k T s 18 hs
  refine le_trans ?_ he
  unfold read
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [compute,finish_eq]
  exact (Finset.inf'_le _ (Finset.mem_univ (s 18))).trans
    (Finset.inf'_le _ (Finset.mem_univ (prev s 18)))

end Witsenhausen.ChainCertificate.DP.Capped
