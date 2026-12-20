module

public import Witsenhausen.CachedDP

@[expose] public section

/-! Sorted predecessor pruning for the integer chain. All corrections
are nonnegative. Once a running minimum reaches the next base cost,
the entire remaining suffix is irrelevant, including in the special
four-point scans. Sorting is shared across every successor of a row. -/
namespace Witsenhausen.ChainCertificate.DP.Pruned
open Cached

def ranked (v : Row) (b : Symbol) : List Symbol :=
  (indices b).mergeSort fun i j => decide ((v i).base ≤ (v j).base)

def Sorted (v : Row) (l : List Symbol) := l.Pairwise (fun i j => (v i).base ≤ (v j).base)

theorem ranked_sorted (v : Row) (b : Symbol) : Sorted v (ranked v b) := by
  let cmp := fun i j => decide ((v i).base ≤ (v j).base)
  have ht : ∀ i j k, cmp i j → cmp j k → cmp i k := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ hi hj => hi.trans hj
  have hh : ∀ i j, (cmp i j || cmp j i) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  simpa only [Sorted,ranked,cmp,decide_eq_true_eq] using List.pairwise_mergeSort ht hh (indices b)

def scanMin (v : Row) (f : Symbol → ℕ) : List Symbol → ℕ → ℕ
  | [], x => x
  | a::l, x =>
    if x ≤ (v a).base then x else scanMin v f l (min x (f a))

theorem scan_spec (v : Row) (f : Symbol → ℕ) (hf : ∀ i, (v i).base ≤ f i)
    (l : List Symbol) (hl : Sorted v l) (x y : ℕ) :
    y ≤ scanMin v f l x ↔ y ≤ x ∧ ∀ a ∈ l, y ≤ f a := by
  induction l generalizing x with
  | nil => simp [scanMin]
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hl
    rw [scanMin]
    split
    · rename_i hx
      refine ⟨fun hy => ⟨hy,?_⟩,fun h => h.1⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hy.trans (hx.trans (hf _))
      · exact hy.trans (hx.trans ((ha i hi).trans (hf _)))
    · simp only [ih ht,le_min_iff,List.forall_mem_cons,and_assoc]

theorem scan_least (v : Row) (b : Symbol) (hb : b ≠ overflow) (f : Symbol → ℕ)
    (hf : ∀ i, (v i).base ≤ f i) (ho : f overflow = (v overflow).base) :
    scanMin v f (ranked v b) (v overflow).base = least b f := by
  have h (y : ℕ) : y ≤ scanMin v f (ranked v b) (v overflow).base ↔ y ≤ least b f := by
    rw [scan_spec v f hf _ (ranked_sorted v b)]
    constructor
    · rintro ⟨hy,hl⟩
      refine Finset.le_inf' _ _ fun i hi => ?_
      by_cases he : i = overflow
      · rwa [he,ho]
      · apply hl
        rw [ranked,List.mem_mergeSort,indices_spec hb]
        exact ⟨he,(Finset.mem_filter.mp hi).2⟩
    · intro hy
      rw [← ho]
      refine ⟨hy.trans (least_le _ (by simp [spacing])),?_⟩
      intro i hi
      rw [ranked,List.mem_mergeSort,indices_spec hb] at hi
      exact hy.trans (least_le _ hi.2)
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

def inspect (v : Row) (f : Symbol → ℕ) : List Symbol → ℕ → ℕ
  | [], _ => 0
  | a::l, x =>
    if x ≤ (v a).base then 0 else 1 + inspect v f l (min x (f a))

/-- Even without a good initial incumbent, the scan never evaluates a
predecessor whose base strictly exceeds the final optimum. -/
theorem inspect_bound (v : Row) (f : Symbol → ℕ) (hf : ∀ i, (v i).base ≤ f i)
    (l : List Symbol) (hl : Sorted v l) (x : ℕ) :
    inspect v f l x ≤ (l.filter fun a => decide ((v a).base ≤ scanMin v f l x)).length := by
  induction l generalizing x with
  | nil => simp [inspect]
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hl
    rw [inspect,scanMin]
    by_cases hx : x ≤ (v a).base
    · simp [hx]
    · have he : (v a).base ≤ scanMin v f l (min x (f a)) :=
        (scan_spec v f hf _ ht _ _).mpr ⟨le_min (le_of_not_ge hx) (hf _),
          fun i hi => (ha i hi).trans (hf i)⟩
      simp only [hx,↓reduceIte,List.filter_cons,decide_eq_true_eq,he,List.length_cons]
      exact (Nat.add_comm _ _).le.trans (Nat.succ_le_succ (ih ht _))

theorem regular {j : ℕ} {a b c : Symbol}
    (h : active j (spacing a b) (spacing b c)) : b ≠ overflow := by
  intro he
  have hh : spacing b c ≤ 720 := h.2.1
  simp [he,spacing] at hh

def minimumAt (T : Tables) (j : ℕ) (v : Row) (b c w : Symbol) (l : List Symbol) :=
  if active j (spacing w b) (spacing b c) then
    scanMin v (candidate T j v b c) l (v overflow).base
  else (v w).base

theorem minimum_eq (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) :
    minimumAt T j v b c (best v) (ranked v b) = low T j v b c := by
  unfold minimumAt low
  split
  · rename_i h
    refine scan_least v b (regular h) _ (candidate_ge _ _ _ _ _) ?_
    have ho := overflow_zero T j v b c none
    have hf : four T j (spacing overflow b) (spacing b c) none = 0 := by
      unfold four
      split
      · cases bucket (spacing overflow b) <;> rfl
      · rfl
    simpa only [corrected,hf,Nat.add_zero] using ho
  · rfl

def updateAt (T : Tables) (j : ℕ) (v : Row) (b c w : Symbol) (l : List Symbol) : Entry :=
  let m := minimumAt T j v b c w l
  let x := m + common T j b c
  if special j (spacing w b) (spacing b c) then
    ⟨x,Vector.ofFn fun q =>
      scanMin v (corrected T j v b c (some q)) l (v overflow).base - m⟩
  else plain x

theorem update_eq (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) :
    unpack (updateAt T j v b c (best v) (ranked v b)) = step T j v b c := by
  unfold updateAt
  rw [minimum_eq]
  by_cases h : special j (spacing (best v) b) (spacing b c)
  · have he (q : Bin) : scanMin v (corrected T j v b c (some q)) (ranked v b) (v overflow).base =
        least b (corrected T j v b c (some q)) :=
      scan_least v b (regular (special_active h)) _
        (fun i => (candidate_ge T j v b c i).trans (Nat.le_add_right _ _))
        (overflow_zero _ _ _ _ _ _)
    simp [h,unpack,step,he]
  · simp [h,unpack_plain,step]

def advance (T : Tables) (j : ℕ) (m : Matrix) : Matrix :=
  let wins := summary m
  let lists := Vector.ofFn fun b => ranked (view m b) b
  Vector.ofFn fun c => Vector.ofFn fun b =>
    if spacing b c < 0 then plain sentinel
    else updateAt T j (view m b) b c wins[b.val] lists[b.val]

theorem advance_eq (T : Tables) (j : ℕ) (m : Matrix) :
    advance T j m = Cached.advance T j m := by
  have hu (v : Row) (b c : Symbol) :
      updateAt T j v b c (best v) (ranked v b) = update T j v b c (best v) (indices b) := by
    have h := (update_eq T j v b c).trans (Cached.update_eq T j v b c).symm
    have hinj : Function.Injective unpack := by
      rintro ⟨x,u⟩ ⟨y,t⟩ he
      simp only [unpack,Message.mk.injEq] at he
      rw [he.1,show u = t from by
        ext i hi
        exact congrFun he.2 ⟨i,hi⟩]
    exact hinj h
  simp only [advance,Cached.advance,summary_eq,Vector.getElem_ofFn,Fin.eta,predecessors,hu]

def compute (T : Tables) :=
  finish ((List.range 18).foldl (fun m j => advance T (j+1) m) (initial T))

theorem compute_eq (T : Tables) : compute T = result T := by
  simp only [compute,advance_eq]
  exact Cached.compute_eq T

end Witsenhausen.ChainCertificate.DP.Pruned
