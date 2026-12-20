module

public import Witsenhausen.LowerCertificate

@[expose] public section

/-!
# Integer dynamic programming for the nineteen-point chain

Displacement symbols are shifted by 360. Index 721 denotes overflow.
Costs are natural numbers in trillionths. A message stores its base
and eight differences indexed by the bin of the next gap.

The proof treats the local tables as nonnegative integer data. It does
not rely on floating point, or on any reported output of a numerical run.
-/
namespace Witsenhausen.ChainCertificate.DP

abbrev Symbol := Fin 722
abbrev Bin := Fin 8
def overflow : Symbol := 721
def sentinel : ℕ := 10^17

def spacing (a b : Symbol) : ℤ :=
  if a = overflow ∨ b = overflow then 721 else 203 + (b.val:ℤ) - a.val

def bucket (g : ℤ) : Option Bin :=
  if g ≤ 7 then some 0 else if g ≤ 10 then some 1 else
  if g ≤ 13 then some 2 else if g ≤ 16 then some 3 else
  if g ≤ 20 then some 4 else if g ≤ 27 then some 5 else
  if g ≤ 40 then some 6 else if g ≤ 72 then some 7 else none

theorem bucket_none (g : ℤ) : bucket g = none ↔ 72 < g := by
  unfold bucket
  split_ifs <;> simp <;> omega

theorem loop_limit (a b : Symbol) (hb : b ≠ overflow) :
    a.val < min 721 (203+b.val+1) ↔ a ≠ overflow ∧ 0 ≤ spacing a b := by
  unfold spacing
  by_cases h : a = overflow
  · subst a
    simp [overflow]
  · have : a.val ≠ 721 := fun he => h (Fin.ext he)
    rw [ite_eq_right (not_or_intro h hb), and_iff_right h,lt_min_iff]
    omega

structure Tables where
  effort : ℕ → Symbol → ℕ
  binary : ℕ → ℕ → ℕ
  left : ℕ → ℕ → ℕ → ℕ
  right : ℕ → ℕ → ℕ → ℕ
  mixed : ℕ → ℕ → Bin → Bin → ℕ

structure Message where
  base : ℕ
  bonus : Bin → ℕ

abbrev Row := Symbol → Message
abbrev Layer := Symbol → Row

def read (v : Message) (q : Option Bin) : ℕ :=
  v.base + match q with
    | none => 0
    | some i => v.bonus i

def common (T : Tables) (j : ℕ) (b c : Symbol) :=
  T.effort j c + if b = overflow ∨ c = overflow then 0
    else T.binary j (spacing b c).toNat

def triple (T : Tables) (j : ℕ) (g t : ℤ) :=
  if 2 ≤ j ∧ t ≤ 720 ∧ g ≤ 720 then
    (if g ≤ 140 then T.left j g.toNat t.toNat else 0) +
    (if t ≤ 140 then T.right j t.toNat g.toNat else 0)
  else 0

def four (T : Tables) (j : ℕ) (g t : ℤ) (q : Option Bin) :=
  if 2 ≤ j ∧ j < 18 ∧ 320 ≤ t ∧ t ≤ 720 then
    match bucket g, q with
    | some p, some u => T.mixed j t.toNat p u
    | _, _ => 0
  else 0

def oldBin (j : ℕ) (g t : ℤ) :=
  if 2 ≤ j ∧ 320 ≤ g ∧ g ≤ 720 then bucket t else none

def candidate (T : Tables) (j : ℕ) (v : Row) (b c a : Symbol) :=
  let g := spacing a b
  let t := spacing b c
  read (v a) (oldBin j g t) + triple T j g t

def corrected (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) (q : Option Bin) (a : Symbol) :=
  candidate T j v b c a + four T j (spacing a b) (spacing b c) q

theorem candidate_ge (T : Tables) (j : ℕ) (v : Row) (b c a : Symbol) :
    (v a).base ≤ candidate T j v b c a := by
  unfold candidate read
  dsimp only
  omega

theorem skip (T : Tables) (j : ℕ) (v : Row) (b c a : Symbol) (low : ℕ)
    (h : low ≤ (v a).base) :
    min low (candidate T j v b c a) = low :=
  min_eq_left (h.trans (candidate_ge T j v b c a))

def active (j : ℕ) (g t : ℤ) :=
  2 ≤ j ∧ t ≤ 720 ∧ g ≤ 720 ∧ min g t ≤ 140

def special (j : ℕ) (g t : ℤ) :=
  2 ≤ j ∧ j < 18 ∧ 320 ≤ t ∧ t ≤ 720 ∧ bucket g ≠ none

instance (j : ℕ) (g t : ℤ) : Decidable (active j g t) := by unfold active; infer_instance
instance (j : ℕ) (g t : ℤ) : Decidable (special j g t) := by unfold special; infer_instance

theorem special_active {j : ℕ} {g t : ℤ} (h : special j g t) : active j g t := by
  unfold special at h
  have hg : ¬72 < g := fun hh => h.2.2.2.2 ((bucket_none _).mpr hh)
  unfold active
  omega

theorem inactive_free (T : Tables) (j : ℕ) (v : Row) (b c a : Symbol)
    (h : ¬active j (spacing a b) (spacing b c)) :
    candidate T j v b c a = (v a).base := by
  let g := spacing a b
  let t := spacing b c
  change ¬active j g t at h
  unfold active at h
  have ho : oldBin j g t = none := by
    unfold oldBin
    split
    · exact (bucket_none _).mpr (by omega)
    · rfl
  have ht : triple T j g t = 0 := by
    unfold triple
    split_ifs <;> omega
  change read (v a) (oldBin j g t) + triple T j g t = _
  rw [ho,ht]
  simp [read]

def feasible (b : Symbol) := Finset.univ.filter fun a => 0 ≤ spacing a b

theorem feasible_nonempty (b : Symbol) : (feasible b).Nonempty := by
  exact ⟨overflow, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spacing]⟩⟩

def least (b : Symbol) (f : Symbol → ℕ) := (feasible b).inf' (feasible_nonempty b) f


def minimum (v : Row) :=
  Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset Symbol).Nonempty)
    (fun a => (v a).base)

theorem best_exists (v : Row) :
    (Finset.univ.filter fun a => (v a).base = minimum v).Nonempty := by
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset Symbol).Nonempty) (fun a => (v a).base)
  exact ⟨a,Finset.mem_filter.mpr ⟨ha,he.symm⟩⟩

def best (v : Row) : Symbol := (Finset.univ.filter fun a => (v a).base = minimum v).min'
  (best_exists v)

theorem best_le (v : Row) (a : Symbol) : (v (best v)).base ≤ (v a).base := by
  have he : (v (best v)).base = minimum v :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (best_exists v))).2
  exact he.le.trans (Finset.inf'_le _ (Finset.mem_univ a))

def low (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) :=
  if active j (spacing (best v) b) (spacing b c) then least b (candidate T j v b c)
  else (v (best v)).base

theorem least_le {b a : Symbol} (f : Symbol → ℕ) (h : 0 ≤ spacing a b) :
    least b f ≤ f a :=
  Finset.inf'_le f (show a ∈ feasible b from Finset.mem_filter.mpr ⟨Finset.mem_univ a,h⟩)

theorem low_le (T : Tables) (j : ℕ) (v : Row) (b c a : Symbol) (h : 0 ≤ spacing a b) :
    low T j v b c ≤ candidate T j v b c a := by
  unfold low
  split
  · exact least_le _ h
  · exact (best_le v a).trans (candidate_ge T j v b c a)

theorem low_exact (T : Tables) (j : ℕ) (v : Row) (b c : Symbol)
    (h : 0 ≤ spacing (best v) b) :
    low T j v b c = least b (candidate T j v b c) := by
  unfold low
  split
  · rfl
  · rename_i ha
    apply le_antisymm
    · exact Finset.le_inf' _ _ (fun a _ => (best_le v a).trans (candidate_ge T j v b c a))
    · exact (least_le _ h).trans_eq (inactive_free T j v b c _ ha)

def step (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) : Message :=
  let m := low T j v b c
  ⟨m + common T j b c, fun q =>
    if special j (spacing (best v) b) (spacing b c) then
      least b (corrected T j v b c (some q)) - m
    else 0⟩

theorem correction_nonneg (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) (q : Option Bin) :
    low T j v b c ≤ least b (corrected T j v b c q) := by
  apply Finset.le_inf' _ _
  intro a ha
  exact (low_le T j v b c a (Finset.mem_filter.mp ha).2).trans (Nat.le_add_right _ _)

theorem special_exact (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) (q : Bin)
    (hs : special j (spacing (best v) b) (spacing b c)) :
    read (step T j v b c) (some q) =
      least b (corrected T j v b c (some q)) + common T j b c := by
  simp only [step,read,ite_eq_left hs]
  have := correction_nonneg T j v b c (some q)
  omega

theorem transition_le (T : Tables) (j : ℕ) (v : Row) (b c a : Symbol) (q : Option Bin)
    (ha : 0 ≤ spacing a b) :
    read (step T j v b c) q ≤ corrected T j v b c q a + common T j b c := by
  have h : low T j v b c ≤ corrected T j v b c q a :=
    (correction_nonneg T j v b c q).trans (least_le _ ha)
  cases q with
  | none => simpa only [step,read,Nat.add_zero] using Nat.add_le_add_right h (common T j b c)
  | some q =>
    by_cases hs : special j (spacing (best v) b) (spacing b c)
    · rw [special_exact T j v b c q hs]
      exact Nat.add_le_add_right (least_le _ ha) _
    · simp only [step,read,ite_eq_right hs,Nat.add_zero]
      exact Nat.add_le_add_right h _


/-- The first coordinate of a layer is the latest symbol. -/
def layer (T : Tables) : ℕ → Layer
  | 0 => fun b a => ⟨if a = overflow then T.effort 0 b else sentinel, fun _ => 0⟩
  | j+1 => fun c b =>
    if spacing b c < 0 then ⟨sentinel,fun _ => 0⟩
    else step T (j+1) (layer T j b) b c

def result (T : Tables) :=
  Finset.univ.inf' Finset.univ_nonempty fun c : Symbol =>
    Finset.univ.inf' Finset.univ_nonempty fun b : Symbol => (layer T 18 c b).base

def prev (s : ℕ → Symbol) : ℕ → Symbol
  | 0 => overflow
  | j+1 => s j

def future (s : ℕ → Symbol) (j : ℕ) :=
  oldBin (j+1) (spacing (prev s j) (s j)) (spacing (s j) (s (j+1)))

def localCost (T : Tables) (s : ℕ → Symbol) (j : ℕ) :=
  let g := spacing (prev s j) (s j)
  let t := spacing (s j) (s (j+1))
  let q := bucket (spacing (s (j+1)) (s (j+2)))
  triple T (j+1) g t + four T (j+1) g t q + common T (j+1) (s j) (s (j+1))

def pathCost (T : Tables) (s : ℕ → Symbol) (n : ℕ) :=
  T.effort 0 (s 0) + ∑ j ∈ Finset.range n, localCost T s j

theorem future_four (T : Tables) (s : ℕ → Symbol) (j : ℕ) (g : ℤ) :
    four T (j+1) g (spacing (s j) (s (j+1))) (future s (j+1)) =
      four T (j+1) g (spacing (s j) (s (j+1))) (bucket (spacing (s (j+1)) (s (j+2)))) := by
  unfold four
  split
  · have he : future s (j+1) = bucket (spacing (s (j+1)) (s (j+2))) := by
      unfold future oldBin
      rw [prev]
      exact ite_eq_left (by omega)
    rw [he]
  · rfl

theorem prefix_le (T : Tables) (s : ℕ → Symbol) (n : ℕ)
    (hs : ∀ j < n, 0 ≤ spacing (s j) (s (j+1))) :
    read (layer T n (s n) (prev s n)) (future s n) ≤ pathCost T s n := by
  induction n with
  | zero =>
    simp only [pathCost,prev,layer,read,↓reduceIte,Finset.range_zero,Finset.sum_empty]
    cases future s 0 <;> simp
  | succ j ih =>
    have h := hs j (by omega)
    have ha : 0 ≤ spacing (prev s j) (s j) := by
      cases j with
      | zero => simp [prev,spacing]
      | succ i => exact hs i (by omega)
    have h₀ := ih (fun i hi => hs i (by omega))
    have hstep : layer T (j+1) (s (j+1)) (s j) =
        step T (j+1) (layer T j (s j)) (s j) (s (j+1)) := by
      rw [layer]
      exact ite_eq_right (not_lt.mpr h)
    rw [prev,hstep]
    refine (transition_le T (j+1) (layer T j (s j)) (s j) (s (j+1))
      (prev s j) (future s (j+1)) ha).trans ?_
    unfold corrected candidate
    rw [future_four]
    unfold pathCost at h₀ ⊢
    unfold future at h₀
    rw [Finset.sum_range_succ]
    simp only [localCost] at h₀ ⊢
    omega

/-- The result bounds every feasible chain with all eligible local charges,
including four-point terms omitted by the special-case test. -/
theorem nineteen_le (T : Tables) (s : ℕ → Symbol)
    (hs : ∀ j < 18, 0 ≤ spacing (s j) (s (j+1))) :
    result T ≤ pathCost T s 18 := by
  have he := prefix_le T s 18 hs
  refine le_trans ?_ he
  unfold read
  refine le_trans ?_ (Nat.le_add_right _ _)
  unfold result
  exact (Finset.inf'_le _ (Finset.mem_univ (s 18))).trans
    (Finset.inf'_le _ (Finset.mem_univ (prev s 18)))




theorem overflow_zero (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) (q : Option Bin) :
    corrected T j v b c q overflow = (v overflow).base := by
  have h : spacing overflow b = 721 := by simp [spacing]
  have ho : bucket 721 = none := (bucket_none _).mpr (by decide)
  unfold corrected candidate
  simp only [h]
  have ht : triple T j 721 (spacing b c) = 0 := by
    unfold triple
    exact ite_eq_right (by omega)
  have he : oldBin j 721 (spacing b c) = none := by
    unfold oldBin
    exact ite_eq_right (by omega)
  have hf : four T j 721 (spacing b c) q = 0 := by
    unfold four
    rw [ho]
    split <;> rfl
  simp [ht,he,hf,read]

theorem low_overflow (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) :
    low T j v b c ≤ (v overflow).base := by
  have h := (correction_nonneg T j v b c none).trans
    (least_le _ (show 0 ≤ spacing overflow b by simp [spacing]))
  exact h.trans_eq (overflow_zero T j v b c none)

def unitCap := 200*10^12

structure Bounded (T : Tables) : Prop where
  effort : ∀ j a, T.effort j a ≤ unitCap
  binary : ∀ j t, T.binary j t ≤ unitCap
  left : ∀ j g t, T.left j g t ≤ unitCap
  right : ∀ j t g, T.right j t g ≤ unitCap
  mixed : ∀ j t p q, T.mixed j t p q ≤ unitCap

theorem layer_step (T : Tables) (j : ℕ) (a b : Symbol) (ha : 0 ≤ spacing a b) :
    layer T (j+1) b a = step T (j+1) (layer T j a) a b := by
  rw [layer]
  exact ite_eq_right (not_lt.mpr ha)

theorem layer_invalid (T : Tables) (i : ℕ) (a b : Symbol) (hn : spacing a b < 0) :
    (layer T i b a).base = sentinel := by
  have ha : a ≠ overflow := by intro he; rw [he] at hn; simp [spacing] at hn
  cases i with
  | zero =>
    change (if a = overflow then T.effort 0 b else sentinel) = sentinel
    exact ite_eq_right ha
  | succ i =>
    have he : layer T (i+1) b a = ⟨sentinel,fun _ => 0⟩ := by
      rw [layer]
      exact ite_eq_left hn
    rw [he]

theorem base_cap (T : Tables) (h : Bounded T) (j : ℕ) (b a : Symbol)
    (ha : 0 ≤ spacing a b) (h₀ : j = 0 → a = overflow) :
    (layer T j b a).base ≤ (2*j+1)*unitCap := by
  induction j generalizing b a with
  | zero =>
    rw [layer,h₀ rfl]
    simpa using h.effort 0 b
  | succ j ih =>
    have hb := ih a overflow (by simp [spacing]) (fun _ => rfl)
    have hl := (low_overflow T (j+1) (layer T j a) a b).trans hb
    have hc : common T (j+1) a b ≤ 2*unitCap := by
      unfold common
      have he := h.effort (j+1) b
      have hf := h.binary (j+1) (spacing a b).toNat
      split <;> omega
    rw [layer_step T j a b ha]
    dsimp only [step]
    exact (Nat.add_le_add hl hc).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega))

theorem best_feasible (T : Tables) (h : Bounded T) (j : ℕ) (hj : j ≤ 18) (b : Symbol) :
    0 ≤ spacing (best (layer T j b)) b := by
  let a := best (layer T j b)
  have hh := (best_le (layer T j b) overflow).trans
    (base_cap T h j b overflow (by simp [spacing]) (fun _ => rfl))
  have hb : (layer T j b a).base < sentinel :=
    hh.trans_lt ((Nat.mul_le_mul_right unitCap (show 2*j+1 ≤ 37 by omega)).trans_lt (by decide))
  change 0 ≤ spacing a b
  by_contra! hn
  exact (layer_invalid T j a b hn).not_lt hb

theorem optimized_low_exact (T : Tables) (h : Bounded T) (j : ℕ) (hj : j ≤ 18)
    (b c : Symbol) :
    low T (j+1) (layer T j b) b c =
      least b (candidate T (j+1) (layer T j b) b c) :=
  low_exact _ _ _ _ _ (best_feasible T h j hj b)


/-- Indices traversed by the regular predecessor loop. The overflow entry
is the initial accumulator and is never part of this list. -/
def indices (b : Symbol) :=
  (List.finRange 722).filter fun a => decide (a.val < min 721 (203+b.val+1))

theorem indices_spec {a b : Symbol} (hb : b ≠ overflow) :
    a ∈ indices b ↔ a ≠ overflow ∧ 0 ≤ spacing a b := by
  simp only [indices,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  exact loop_limit a b hb

private theorem fold_min (f : Symbol → ℕ) (l : List Symbol) (x y : ℕ) :
    x ≤ l.foldl (fun m a => min m (f a)) y ↔ x ≤ y ∧ ∀ a ∈ l, x ≤ f a := by
  induction l generalizing y with
  | nil => simp
  | cons a l ih => simp [ih,le_min_iff,and_assoc]

theorem loop_exact (v : Row) (b : Symbol) (hb : b ≠ overflow) (f : Symbol → ℕ)
    (h : ∀ a, (v a).base ≤ f a) (h₀ : f overflow = (v overflow).base) (prune : Bool) :
    (indices b).foldl (fun m a =>
        if prune ∧ m ≤ (v a).base then m else min m (f a)) (v overflow).base =
      least b f := by
  have he : (fun m a => if prune ∧ m ≤ (v a).base then m else min m (f a)) =
      (fun m a => min m (f a)) := by
    funext m a
    split
    · rename_i hm
      exact (min_eq_left (hm.2.trans (h a))).symm
    · rfl
  rw [he]
  apply le_antisymm
  · apply Finset.le_inf' _ _
    intro a ha
    have ht := (fold_min f (indices b) _ (v overflow).base).mp le_rfl
    by_cases hh : a = overflow
    · rw [hh,h₀]; exact ht.1
    · exact ht.2 a ((indices_spec hb).mpr ⟨hh,(Finset.mem_filter.mp ha).2⟩)
  · rw [fold_min,← h₀]
    exact ⟨least_le _ (by simp [spacing]), fun a ha => least_le _ ((indices_spec hb).mp ha).2⟩

theorem active_loop (T : Tables) (j : ℕ) (v : Row) (b c : Symbol)
    (ha : active j (spacing (best v) b) (spacing b c)) :
    (indices b).foldl (fun m a =>
      if ¬special j (spacing (best v) b) (spacing b c) ∧ m ≤ (v a).base
      then m else min m (candidate T j v b c a)) (v overflow).base =
      low T j v b c := by
  have hb : b ≠ overflow := by
    intro he
    have h : spacing b c ≤ 720 := ha.2.1
    simp [he,spacing] at h
  have h₀ : candidate T j v b c overflow = (v overflow).base := by
    have h := overflow_zero T j v b c none
    have hf : four T j (spacing overflow b) (spacing b c) none = 0 := by
      unfold four
      split
      · cases bucket (spacing overflow b) <;> rfl
      · rfl
    simpa only [corrected,hf,Nat.add_zero] using h
  have hh := loop_exact v b hb _ (candidate_ge T j v b c) h₀
    (decide (¬special j (spacing (best v) b) (spacing b c)))
  rw [low,ite_eq_left ha]
  simpa only [decide_eq_true_eq] using hh

theorem special_loop (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) (q : Bin)
    (hs : special j (spacing (best v) b) (spacing b c)) :
    (indices b).foldl (fun m a =>
      min m (corrected T j v b c (some q) a)) (v overflow).base + common T j b c =
      read (step T j v b c) (some q) := by
  have hb : b ≠ overflow := by
    intro he
    have h : spacing b c ≤ 720 := (special_active hs).2.1
    simp [he,spacing] at h
  have hh := loop_exact v b hb (corrected T j v b c (some q))
    (fun a => (candidate_ge T j v b c a).trans (Nat.le_add_right _ _))
    (overflow_zero T j v b c (some q)) false
  rw [special_exact T j v b c q hs]
  exact congrArg (· + common T j b c) (by simpa using hh)

theorem best_first (v : Row) (a : Symbol) (ha : (v a).base = (v (best v)).base) :
    best v ≤ a := by
  have he : (v (best v)).base = minimum v :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (best_exists v))).2
  exact Finset.min'_le (Finset.univ.filter fun b => (v b).base = minimum v) a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha.trans he⟩)

theorem bonus_cap (T : Tables) (h : Bounded T) (j : ℕ) (hj : j ≤ 18)
    (a b : Symbol) (q : Bin) : (layer T j b a).bonus q ≤ 37*unitCap := by
  cases j with
  | zero => simp [layer]
  | succ j =>
    by_cases hp : 0 ≤ spacing a b
    · rw [layer_step T j a b hp]
      dsimp only [step]
      split
      · apply le_trans (Nat.sub_le _ _)
        refine (least_le _ (show 0 ≤ spacing overflow a by simp [spacing])).trans ?_
        rw [overflow_zero]
        exact (base_cap T h j a overflow (by simp [spacing]) (fun _ => rfl)).trans
          (Nat.mul_le_mul_right _ (by omega))
      · exact Nat.zero_le _
    · have he : layer T (j+1) b a = ⟨sentinel,fun _ => 0⟩ := by
        rw [layer]
        exact ite_eq_left (lt_of_not_ge hp)
      rw [he]
      exact Nat.zero_le _

/-- All updated candidate costs on regular iterations of the predecessor
loop are below the sentinel, including incoming and outgoing corrections. -/
theorem below_sentinel (T : Tables) (h : Bounded T) (j : ℕ) (hj : 1 ≤ j) (hj' : j < 18)
    (a b c : Symbol) (ha : 0 ≤ spacing a b) (q : Option Bin) :
    corrected T (j+1) (layer T j b) b c q a + common T (j+1) b c < sentinel := by
  have hb := (base_cap T h j b a ha (by omega)).trans
    (Nat.mul_le_mul_right unitCap (show 2*j+1 ≤ 37 by omega))
  have hr (p : Option Bin) : read (layer T j b a) p ≤ 74*unitCap := by
    unfold read
    cases p with
    | none => dsimp only; omega
    | some u => dsimp only; have := bonus_cap T h j (by omega) a b u; omega
  have ht (g t : ℤ) : triple T (j+1) g t ≤ 2*unitCap := by
    have hl := h.left (j+1) g.toNat t.toNat
    have hv := h.right (j+1) t.toNat g.toNat
    unfold triple
    split_ifs <;> omega
  have hf (g t : ℤ) : four T (j+1) g t q ≤ unitCap := by
    unfold four
    split
    · split
      · exact h.mixed _ _ _ _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hc : common T (j+1) b c ≤ 2*unitCap := by
    unfold common
    have he := h.effort (j+1) c
    have hu := h.binary (j+1) (spacing b c).toNat
    split <;> omega
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hr _) (ht _ _)) (hf _ _)) hc).trans_lt
    (by decide)

end Witsenhausen.ChainCertificate.DP

