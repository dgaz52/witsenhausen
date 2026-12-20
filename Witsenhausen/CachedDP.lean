module

public import Witsenhausen.ChainDP

@[expose] public section

/-! Iterative chain evaluation. A row scan retains the least index among
equal minima. In a layer the scan runs once per row, before any successor
lookups. The eight corrections are stored as values to avoid retaining
closures that refer to earlier layers. -/
namespace Witsenhausen.ChainCertificate.DP.Cached

def pick (v : Row) (a b : Symbol) : Symbol :=
  if (v b).base < (v a).base ∨ ((v b).base = (v a).base ∧ b < a) then b else a

theorem pick_best (v : Row) (a : Symbol) :
    pick v a (best v) = best v ∧ pick v (best v) a = best v := by
  have h := best_le v a
  by_cases he : (v a).base = (v (best v)).base
  · have hh := best_first v a he
    rcases hh.eq_or_lt with hh|hh
    · subst a; simp [pick]
    · simp [pick,he,hh,hh.not_gt]
  · have hl := lt_of_le_of_ne h (Ne.symm he)
    simp [pick,hl,hl.not_gt,he]

theorem fold_best (v : Row) (l : List Symbol) (a : Symbol)
    (ha : a = best v ∨ best v ∈ l) :
    l.foldl (pick v) a = best v := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons b l ih =>
    rw [List.foldl_cons]
    apply ih
    rcases ha with h|h
    · rw [h,(pick_best _ _).2]; exact Or.inl rfl
    · rcases List.mem_cons.mp h with h|h
      · rw [← h,(pick_best _ _).1]; exact Or.inl rfl
      · exact Or.inr h

def winner (v : Row) := (List.finRange 722).foldl (pick v) overflow

theorem winner_eq (v : Row) : winner v = best v :=
  fold_best v _ _ (Or.inr (List.mem_finRange _))

structure Entry where
  base : ℕ
  bonus : Vector ℕ 8

def plain (x : ℕ) : Entry := ⟨x,Vector.replicate 8 0⟩

def unpack (m : Entry) : Message := ⟨m.base,fun q => m.bonus[q.val]⟩

theorem unpack_plain (x : ℕ) : unpack (plain x) = ⟨x,fun _ => 0⟩ := by
  simp [unpack,plain]

abbrev Matrix := Vector (Vector Entry 722) 722

def view (m : Matrix) (b : Symbol) : Row := fun a => unpack m[b.val][a.val]

def summary (m : Matrix) : Vector Symbol 722 := Vector.ofFn fun b => winner (view m b)

theorem summary_eq (m : Matrix) (b : Symbol) : (summary m)[b.val] = best (view m b) := by
  simp [summary,winner_eq]

def scan (T : Tables) (j : ℕ) (v : Row) (b c w : Symbol) (l : List Symbol) :=
  let t := spacing b c
  let g := spacing w b
  if active j g t then
    let prune := decide (¬special j g t)
    l.foldl (fun x a =>
      if prune ∧ x ≤ (v a).base then x else min x (candidate T j v b c a)) (v overflow).base
  else (v w).base

theorem scan_eq (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) :
    scan T j v b c (best v) (indices b) = low T j v b c := by
  dsimp only [scan]
  split
  · rename_i h
    simpa only [decide_eq_true_eq] using active_loop T j v b c h
  · rename_i h
    exact (ite_eq_right h).symm

def correctedScan (T : Tables) (j : ℕ) (v : Row) (b c : Symbol)
    (l : List Symbol) (q : Bin) :=
  l.foldl (fun x a => min x (corrected T j v b c (some q) a)) (v overflow).base

theorem correctedScan_eq (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) (q : Bin)
    (h : special j (spacing (best v) b) (spacing b c)) :
    correctedScan T j v b c (indices b) q = least b (corrected T j v b c (some q)) := by
  have he := special_loop T j v b c q h
  rw [special_exact T j v b c q h] at he
  exact Nat.add_right_cancel he

def update (T : Tables) (j : ℕ) (v : Row) (b c w : Symbol) (l : List Symbol) : Entry :=
  let m := scan T j v b c w l
  let x := m + common T j b c
  if special j (spacing w b) (spacing b c) then
    ⟨x,Vector.ofFn fun q => correctedScan T j v b c l q - m⟩
  else plain x

theorem update_eq (T : Tables) (j : ℕ) (v : Row) (b c : Symbol) :
    unpack (update T j v b c (best v) (indices b)) = step T j v b c := by
  unfold update
  rw [scan_eq]
  by_cases hs : special j (spacing (best v) b) (spacing b c)
  · simp [hs,unpack,step,fun q => correctedScan_eq T j v b c q hs]
  · simp [hs,unpack_plain,step]

def predecessors : Vector (List Symbol) 722 := Vector.ofFn indices

def initial (T : Tables) : Matrix :=
  Vector.ofFn fun b => Vector.ofFn fun a =>
    plain (if a = overflow then T.effort 0 b else sentinel)

def advance (T : Tables) (j : ℕ) (m : Matrix) : Matrix :=
  let wins := summary m
  Vector.ofFn fun c => Vector.ofFn fun b =>
    if spacing b c < 0 then plain sentinel
    else update T j (view m b) b c wins[b.val] predecessors[b.val]

theorem initial_eq (T : Tables) : view (initial T) = layer T 0 := by
  funext b a
  simp [initial,view,layer,unpack_plain]

theorem advance_eq (T : Tables) (j : ℕ) (m : Matrix) (c b : Symbol) :
    view (advance T j m) c b = if spacing b c < 0 then ⟨sentinel,fun _ => 0⟩
      else step T j (view m b) b c := by
  change unpack (advance T j m)[c.val][b.val] = _
  simp only [advance,predecessors,Vector.getElem_ofFn,Fin.eta,summary_eq]
  split
  · exact unpack_plain _
  · exact update_eq _ _ _ _ _

def layers (T : Tables) (n : ℕ) : Matrix :=
  (List.range n).foldl (fun m j => advance T (j+1) m) (initial T)

theorem layers_eq (T : Tables) (n : ℕ) : view (layers T n) = layer T n := by
  induction n with
  | zero => exact initial_eq T
  | succ n ih =>
    have h : layers T (n+1) = advance T (n+1) (layers T n) := by
      simp [layers,List.range_succ]
    rw [h]
    funext c b
    rw [advance_eq,ih,layer]

theorem best_eq (T : Tables) (n : ℕ) (b : Symbol) :
    (summary (layers T n))[b.val] = best (layer T n b) := by
  rw [summary_eq,layers_eq]

theorem low_eq (T : Tables) (n : ℕ) (b c : Symbol) :
    let m := layers T n
    scan T (n+1) (view m b) b c (summary m)[b.val] predecessors[b.val] =
      low T (n+1) (layer T n b) b c := by
  intro m
  have h : predecessors[b.val] = indices b := by simp [predecessors]
  rw [summary_eq,h,scan_eq]
  unfold m
  rw [layers_eq]

def minRow (v : Row) := (v (winner v)).base

theorem minRow_eq (v : Row) : minRow v = minimum v := by
  rw [minRow,winner_eq]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (best_exists v))).2

def finish (m : Matrix) :=
  let mins := Vector.ofFn (fun c => minRow (view m c))
  minRow fun c => ⟨mins[c.val],fun _ => 0⟩

theorem finish_eq (m : Matrix) :
    finish m = Finset.univ.inf' Finset.univ_nonempty (fun c : Symbol => minimum (view m c)) := by
  simp only [finish,minRow_eq,minimum,Vector.getElem_ofFn,Fin.eta]

def compute (T : Tables) := finish (layers T 18)

theorem compute_eq (T : Tables) : compute T = result T := by
  rw [compute,finish_eq,layers_eq]
  rfl

theorem compute_le (T : Tables) (s : ℕ → Symbol)
    (hs : ∀ j < 18, 0 ≤ spacing (s j) (s (j+1))) :
    compute T ≤ pathCost T s 18 := by
  rw [compute_eq]
  exact nineteen_le T s hs

end Witsenhausen.ChainCertificate.DP.Cached
