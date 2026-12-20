module

public import Witsenhausen.CappedDP

@[expose] public section

/-! Group predecessors by the old gap bucket before applying the
four-point correction. Each candidate is formed once and updates one
running minimum. The same eight minima serve every outgoing bin. -/
namespace Witsenhausen.ChainCertificate.DP.Grouped
open Cached Pruned Capped

structure Acc where
  free : ℕ
  bins : Vector ℕ 8

def initialAcc (x : ℕ) : Acc := ⟨x,Vector.replicate 8 x⟩

def add (s : Acc) (p : Option Bin) (x : ℕ) : Acc :=
  match p with
  | none => ⟨min s.free x,s.bins⟩
  | some i => ⟨s.free,s.bins.set i.val (min s.bins[i.val] x)⟩

def query (s : Acc) (f : Bin → ℕ) : ℕ :=
  (List.finRange 8).foldl (fun m i =>
    if m ≤ s.bins[i.val] then m else min m (s.bins[i.val] + f i)) s.free

private theorem fold_le (s : Acc) (f : Bin → ℕ) (l : List Bin) (x y : ℕ) :
    y ≤ l.foldl (fun m i =>
      if m ≤ s.bins[i.val] then m else min m (s.bins[i.val] + f i)) x ↔
      y ≤ x ∧ ∀ i ∈ l, y ≤ s.bins[i.val] + f i := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih,List.forall_mem_cons]
    rw [show (if x ≤ s.bins[a.val] then x else min x (s.bins[a.val]+f a)) =
      min x (s.bins[a.val]+f a) by
        split
        · rename_i h
          exact (min_eq_left (h.trans (Nat.le_add_right _ _))).symm
        · rfl,le_min_iff,and_assoc]

theorem query_spec (s : Acc) (f : Bin → ℕ) (y : ℕ) :
    y ≤ query s f ↔ y ≤ s.free ∧ ∀ i : Bin, y ≤ s.bins[i.val] + f i := by
  simp only [query,fold_le,List.mem_finRange,true_implies]

theorem query_le (s : Acc) (f : Bin → ℕ) : query s f ≤ s.free :=
  ((query_spec _ _ _).mp le_rfl).1

theorem query_initial (x : ℕ) (f : Bin → ℕ) : query (initialAcc x) f = x := by
  refine le_antisymm (query_le _ _) ((query_spec _ _ _).mpr ⟨le_rfl,fun i => ?_⟩)
  simp [initialAcc]

def price (f : Bin → ℕ) (p : Option Bin) : ℕ := p.elim 0 f

theorem query_add (s : Acc) (f : Bin → ℕ) (p : Option Bin) (x : ℕ) :
    query (add s p x) f = min (query s f) (x + price f p) := by
  have he (y : ℕ) : y ≤ query (add s p x) f ↔ y ≤ min (query s f) (x + price f p) := by
    rw [query_spec,le_min_iff,query_spec]
    cases p with
    | none => simp [add,price,le_min_iff,and_assoc,and_comm]
    | some i =>
      simp only [add,price,Option.elim_some,Vector.getElem_set]
      constructor
      · rintro ⟨hy,hh⟩
        refine ⟨⟨hy,fun j => ?_⟩,?_⟩
        · specialize hh j
          split at hh
          · rename_i h
            have : i = j := Fin.ext h
            subst j
            omega
          · exact hh
        · specialize hh i
          simp only [↓reduceIte] at hh
          omega
      · rintro ⟨⟨hy,hh⟩,hx⟩
        refine ⟨hy,fun j => ?_⟩
        specialize hh j
        split
        · rename_i h
          have : i = j := Fin.ext h
          subst j
          omega
        · exact hh
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

theorem limited_stop (v : Row) (f : Symbol → ℕ) (k : ℕ) (l : List Symbol) (x : ℕ)
    (h : ∀ a ∈ l, x ≤ (v a).base) : limited v f k l x = x := by
  cases l with
  | nil => cases k <;> rfl
  | cons a l =>
    have ha := h a List.mem_cons_self
    cases k <;> simp [limited,ha]

theorem limited_step (v : Row) (f : Symbol → ℕ) (hf : ∀ a, (v a).base ≤ f a)
    (k : ℕ) (a : Symbol) (l : List Symbol) (hl : Sorted v (a::l)) (x : ℕ) :
    limited v f (k+1) (a::l) x = limited v f k l (min x (f a)) := by
  rw [limited]
  split
  · rename_i hx
    rw [min_eq_left (hx.trans (hf _))]
    exact (limited_stop v f k l x (fun b hb => hx.trans ((List.pairwise_cons.mp hl).1 b hb))).symm
  · rfl

def gather (v : Row) (f : Symbol → ℕ) (p : Symbol → Option Bin) :
    ℕ → List Symbol → Acc → Acc
  | _, [], s => s
  | 0, a::_, s => add s none (v a).base
  | k+1, a::l, s =>
    if s.free ≤ (v a).base then s else gather v f p k l (add s (p a) (f a))

theorem gather_eq (v : Row) (f : Symbol → ℕ) (p : Symbol → Option Bin)
    (hf : ∀ i, (v i).base ≤ f i) (k : ℕ) (l : List Symbol) (hl : Sorted v l)
    (s : Acc) (cost : Bin → ℕ) :
    query (gather v f p k l s) cost =
      limited v (fun i => f i + price cost (p i)) k l (query s cost) := by
  induction k generalizing l s with
  | zero =>
    cases l with
    | nil => rfl
    | cons a l => simp [gather,query_add,limited,price]
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      rw [gather]
      split
      · rename_i h
        rw [limited,ite_eq_left ((query_le s cost).trans h)]
      · rw [ih _ (List.pairwise_cons.mp hl).2,query_add]
        exact (limited_step v (fun i => f i + price cost (p i))
          (fun i => (hf i).trans (Nat.le_add_right _ _)) k a l hl (query s cost)).symm

def update (k : ℕ) (T : Tables) (j : ℕ) (v : Row) (b c w : Symbol) (l : List Symbol) : Entry :=
  let t := spacing b c
  if special j (spacing w b) t then
    let acc := gather v (candidate T j v b c) (fun a => bucket (spacing a b)) k l
      (initialAcc (v overflow).base)
    let m := query acc (fun _ => 0)
    ⟨m + common T j b c,Vector.ofFn fun q => query acc (fun p => T.mixed j t.toNat p q) - m⟩
  else plain (lowerAt k T j v b c w l + common T j b c)

theorem update_eq (k : ℕ) (T : Tables) (j : ℕ) (v : Row) (b c w : Symbol)
    (l : List Symbol) (hl : Sorted v l) :
    update k T j v b c w l = Capped.updateAt k T j v b c w l := by
  by_cases hs : special j (spacing w b) (spacing b c)
  · have hh : 2 ≤ j ∧ j < 18 ∧ 320 ≤ spacing b c ∧ spacing b c ≤ 720 :=
      ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩
    let p := fun a => bucket (spacing a b)
    let f := candidate T j v b c
    let s := gather v f p k l (initialAcc (v overflow).base)
    have he (g : Bin → ℕ) : query s g =
        limited v (fun i => f i + price g (p i)) k l (v overflow).base := by
      unfold s
      rw [gather_eq v f p (candidate_ge T j v b c) k l hl,query_initial]
    have hm : query s (fun _ => 0) = lowerAt k T j v b c w l := by
      have hz (i) : price (fun _ => 0) (p i) = 0 := by cases p i <;> rfl
      simp only [he,hz,Nat.add_zero,lowerAt,ite_eq_left (special_active hs)]
      rfl
    have hq (q : Bin) : query s (fun i => T.mixed j (spacing b c).toNat i q) =
        limited v (corrected T j v b c (some q)) k l (v overflow).base := by
      rw [he]
      have hf (i : Symbol) : price (fun b' => T.mixed j (spacing b c).toNat b' q) (p i) =
          four T j (spacing i b) (spacing b c) (some q) := by
        unfold four
        rw [ite_eq_left hh]
        unfold p
        cases bucket (spacing i b) <;> rfl
      simp only [hf]
      rfl
    dsimp only [update,Capped.updateAt]
    rw [ite_eq_left hs,ite_eq_left hs]
    unfold s p f at hm hq
    simp only [hm,hq]
  · simp only [update,Capped.updateAt,ite_eq_right hs]

def move (k : ℕ) (T : Tables) (j : ℕ) (m : Matrix) : Matrix :=
  let wins := summary m
  let lists := Vector.ofFn fun b => ranked (view m b) b
  Vector.ofFn fun c => Vector.ofFn fun b =>
    if spacing b c < 0 then plain sentinel
    else update k T j (view m b) b c wins[b.val] lists[b.val]

theorem move_eq (k : ℕ) (T : Tables) (j : ℕ) (m : Matrix) :
    move k T j m = Capped.move k T j m := by
  have h (b c w : Symbol) : update k T j (view m b) b c w (ranked (view m b) b) =
      Capped.updateAt k T j (view m b) b c w (ranked (view m b) b) :=
    update_eq _ _ _ _ _ _ _ _ (ranked_sorted _ _)
  simp only [move,Capped.move,Vector.getElem_ofFn,Fin.eta,h]

def compute (k : ℕ) (T : Tables) :=
  finish ((List.range 18).foldl (fun m j => move k T (j+1) m) (initial T))

theorem compute_eq (k : ℕ) (T : Tables) : compute k T = Capped.compute k T := by
  simp only [compute,move_eq,Capped.compute,Capped.run]

end Witsenhausen.ChainCertificate.DP.Grouped
