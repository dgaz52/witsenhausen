module

public import Witsenhausen.NoiseFinish

@[expose] public section

/-!
# Executing integer row and rectangle reductions

The tables are evaluated once and indexed thereafter. One multiply-add
reserves a schoolbook product and four scans. Selection charges the same
amount for three comparisons and a copy. The arithmetic model excludes
addressing and allocation.
-/
namespace Witsenhausen.Numeric.ScoreExecution

open Bits ScoreBits RationalTables

def price (w : ℕ) := schoolCost w + 4*scanCost w

def width (n : ℕ) := 20*(n+1)

def reduce {α : Type} (w : ℕ) (test : α → α → Bool) (seed : α) :
    List α → α × ℕ
  | [] => (seed,0)
  | i::is =>
    let a := reduce w test seed is
    (if test i a.1 then i else a.1, a.2 + price w)

theorem reduce_price {α : Type} (w : ℕ) (test : α → α → Bool) (seed : α)
    (l : List α) : (reduce w test seed l).2 = l.length * price w := by
  induction l with
  | nil => simp [reduce]
  | cons a l ih => simp only [reduce,ih,List.length_cons,Nat.succ_mul]

theorem reduce_min {α : Type} (w : ℕ) (test : α → α → Bool) (seed : α)
    (R : α → α → Prop) (ht : ∀ i j k, R i j → R j k → R i k)
    (hr : ∀ i, R i i)
    (hc : ∀ i j, if test i j then R i j else R j i)
    (l : List α) : ∀ i ∈ l, R (reduce w test seed l).1 i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i hi
    let j := (reduce w test seed l).1
    have h := hc a j
    change R (if test a j then a else j) i
    by_cases hh : test a j = true <;> simp only [hh, ↓reduceIte] at h ⊢ <;> rcases List.mem_cons.mp hi with rfl|hi
    · exact hr _
    · exact ht _ _ _ h (ih _ hi)
    · exact h
    · exact ih _ hi

def choose {m : ℕ} (w : ℕ) (f : Fin m → ℕ) (i j : Fin m) :=
  cmp w (f i) (f j) && (!(cmp w (f j) (f i)) || cmp w i.val j.val)

theorem choose_action {m : ℕ} (w : ℕ) (hm : 0 < m) (hw : m ≤ 2^w)
    (f : Fin m → ℕ) (g : Fin m → ℚ)
    (hf : ∀ i, f i < 2^w) (he : ∀ i j, f i ≤ f j ↔ g i ≤ g j) :
    (reduce w (choose w f) ⟨0,hm⟩ (List.finRange m)).1 = action hm g := by
  let R := fun i j : Fin m => g i ≤ g j ∧ (g j ≤ g i → i ≤ j)
  have ht : ∀ i j k, R i j → R j k → R i k := by
    intro i j k h h'
    exact ⟨h.1.trans h'.1, fun h₀ =>
      (h.2 (h'.1.trans h₀)).trans (h'.2 (h₀.trans h.1))⟩
  have hc (i j : Fin m) : if choose w f i j then R i j else R j i := by
    simp only [choose, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, cmp_spec w _ _ (hf i) (hf j), cmp_spec w _ _ (hf j) (hf i),
      cmp_spec w _ _ (i.isLt.trans_le hw) (j.isLt.trans_le hw), he]
    split
    · rename_i h
      exact ⟨h.1, fun hj => Fin.le_def.mpr (h.2.resolve_left (not_not.mpr hj))⟩
    · rename_i h
      constructor
      · by_contra h'
        exact h ⟨le_of_not_ge h', Or.inl h'⟩
      · intro hij
        exact le_of_not_ge (fun hji => h ⟨hij,Or.inr (Fin.le_def.mp hji)⟩)
  have h := reduce_min w (choose w f) ⟨0,hm⟩ R ht (fun _ => ⟨le_rfl,fun _ => le_rfl⟩)
    hc (List.finRange m) (action hm g) (by simp)
  exact le_antisymm (h.2 (by rw [action_eq hm g]; exact minimum_le hm g _))
    (action_first hm g _ h.1)

def product (w a b : ℕ) := (school w a b, price w)

def sum {α : Type} [Fintype α] (f : α → ℕ × ℕ) : ℕ × ℕ := ∑ i, f i

theorem sum_eq {α : Type} [Fintype α] (f : α → ℕ × ℕ) :
    sum f = (∑ i, (f i).1, ∑ i, (f i).2) := by
  unfold sum
  generalize (Finset.univ : Finset α) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih => simp [hi,ih]; rfl

structure Entries (z : Params) where
  mass : Fin z.cells → ℕ
  effort : Fin z.cells → Fin z.actions → ℕ
  noise : RectIdx z.m z.l → Fin z.actions → Fin z.cells → ℕ

def build (k σ : ℚ) (p : ℕ) : Entries (params k σ p) :=
  ⟨fun i => (MassCost.mass k σ p i).1,
   fun i j => (EffortCost.effort k σ p i j).1,
   fun r j i => (NoiseFinish.noise k σ p r j i).1⟩

variable {z : Params}

def rowRun (x : Entries z) (w : ℕ) (r : RectIdx z.m z.l) (i : Fin z.cells)
    (j : Fin z.actions) :=
  product w (x.effort i j) (2^z.d) + sum fun q => product w (x.mass q) (x.noise r j q)

theorem row_cost (x : Entries z) (w : ℕ) (r : RectIdx z.m z.l) (i : Fin z.cells)
    (j : Fin z.actions) :
    (rowRun x w r i j).2 = (z.cells+1)*price w := by
  simp [rowRun, sum_eq, product, add_mul, Nat.add_comm]

structure Exact (k σ : ℚ) (x : Entries z) (w : ℕ) : Prop where
  mass : ∀ i, x.mass i = tag z.d ((adaptiveData z k σ).w i)
  effort : ∀ i j, x.effort i j = tag z.d ((adaptiveData z k σ).a i j)
  noise : ∀ r j i, x.noise r j i = tag z.d ((adaptiveData z k σ).h r j i)
  cap : EntryCap z k σ (2^(2*z.d))
  depth : 2*z.d < w
  actions : z.actions ≤ 2^w
  row : ∀ r i j, rowTag z k σ r i j < 2^w
  score : ∀ r, scoreTag z k σ r < 2^w

private theorem certify {k σ : ℚ} {m : Fin z.cells → ℕ}
    {e : Fin z.cells → Fin z.actions → ℕ}
    {b : RectIdx z.m z.l → Fin z.actions → Fin z.cells → ℕ} (n : ℕ)
    (h : EntryCap z k σ (2^(2*z.d))) (hd : z.d ≤ n) (ha : z.actions ≤ n) (hi : z.cells ≤ n)
    (hm : ∀ i, m i = tag z.d ((adaptiveData z k σ).w i))
    (he : ∀ i j, e i j = tag z.d ((adaptiveData z k σ).a i j))
    (hn : ∀ r j i, b r j i = tag z.d ((adaptiveData z k σ).h r j i)) :
    Exact k σ (z:=z) ⟨m,e,b⟩ (width n) := by
  have H := Nat.lt_two_pow_self (n:=n)
  obtain ⟨hr,hv⟩ := cap_bits z (M:=2^(2*z.d)) (2*n) (by omega)
    (hi.trans (H.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ : 2^(3*(2*n)+1) < (2:ℕ)^width n :=
    Nat.pow_lt_pow_right (by decide) (by unfold width; omega)
  have h₂ : 2^(5*(2*n)+1) < (2:ℕ)^width n :=
    Nat.pow_lt_pow_right (by decide) (by unfold width; omega)
  have hw : n ≤ width n := by unfold width; omega
  exact ⟨hm,he,hn,
    h, (show 2*z.d < width n by unfold width; omega),
    ha.trans (H.le.trans (Nat.pow_le_pow_right (by decide) hw)),
    fun r i j => (row_bound z k σ h r i j).trans_lt (hr.trans_lt h₁),
    fun r => (score_bound z k σ h r).trans_lt (hv.trans_lt h₂)⟩

theorem build_exact (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    Exact k σ (build k σ p) (width (scale k σ p)) := by
  let z := params k σ p
  let n := scale k σ p
  have h := entry_cap k σ hk hs p
  have hd : z.d ≤ n := (EffortCost.bounds k σ p).2.2.1
  have ha : z.actions ≤ n := (EffortCost.bounds k σ p).2.2.2.2
  have hi : z.cells ≤ n :=
    (CellCost.parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  unfold build
  refine certify n h hd ha hi ?_ ?_ ?_
  · intro i
    exact (MassCost.mass_tag_costed k σ p i).1
  · intro i j

    exact (EffortCost.effort_entry_costed k σ hk.le p i j).1
  · intro r j i

    exact (NoiseFinish.noise_tag_costed k σ p r j i).1

variable {k σ : ℚ} {x : Entries z} {w : ℕ}

theorem row_eq (h : Exact k σ x w) (r : RectIdx z.m z.l) (i : Fin z.cells)
    (j : Fin z.actions) : (rowRun x w r i j).1 = rowTag z k σ r i j := by
  simp only [rowRun, sum_eq, product, Prod.fst_add, h.effort, h.noise, h.mass, rowTag]
  rw [school_eq _ _ _ (Nat.pow_lt_pow_right (by decide) (show z.d < w by have := h.depth; omega))]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun q _ => school_eq _ _ _
    ((h.cap.h r j q).trans_lt (Nat.pow_lt_pow_right (by decide) h.depth)))

def best (x : Entries z) (w : ℕ) (r : RectIdx z.m z.l) (i : Fin z.cells) :=
  let rows := rowRun x w r i
  let a := reduce w (choose w fun j => (rows j).1)
    (⟨0,by unfold Params.actions; omega⟩ : Fin z.actions) (List.finRange z.actions)
  (a.1, (rows a.1).1, (sum rows).2 + a.2)

theorem best_eq (h : Exact k σ x w) (r : RectIdx z.m z.l) (i : Fin z.cells) :
    let j := policy (adaptiveData z k σ) r i
    (best x w r i).1 = j ∧ (best x w r i).2.1 = rowTag z k σ r i j := by
  intro j
  have he (a b : Fin z.actions) : rowTag z k σ r i a ≤ rowTag z k σ r i b ↔
      row (adaptiveData z k σ) r i a ≤ row (adaptiveData z k σ) r i b := by
    rw [← Nat.cast_le (α:=ℚ), row_tag, row_tag, mul_le_mul_iff_left₀ (by positivity)]
  have ht := choose_action w (adaptiveData z k σ).ht h.actions _ _ (h.row r i) he
  simp only [best, row_eq h, ht]
  exact ⟨rfl,rfl⟩


def scoreRun (x : Entries z) (w : ℕ) (r : RectIdx z.m z.l) :=
  sum fun i =>
    let a := best x w r i
    let b := product w (x.mass i) a.2.1
    (b.1, a.2.2+b.2)

theorem score_eq (h : Exact k σ x w) (r : RectIdx z.m z.l) :
    (scoreRun x w r).1 = scoreTag z k σ r := by
  simp only [scoreRun,sum_eq,product,scoreTag,h.mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(best_eq h r i).2,school_eq _ _ _ (h.row r i _)]

def scorePrice (z : Params) (w : ℕ) :=
  z.cells*(z.actions*((z.cells+1)*price w) + z.actions*price w + price w)

theorem score_cost (x : Entries z) (w : ℕ) (r : RectIdx z.m z.l) :
    (scoreRun x w r).2 = scorePrice z w := by
  simp [scoreRun, best, sum_eq, row_cost, product, reduce_price,scorePrice]

def rectangles (m l : ℕ) : List (RectIdx m l) :=
  List.ofFn (finFunctionFinEquiv (n:=m+1) (m:=2^l)).symm

theorem rect_mem {m l : ℕ} (r : RectIdx m l) : r ∈ rectangles m l := by
  rw [rectangles,List.mem_ofFn]
  exact ⟨finFunctionFinEquiv r, Equiv.symm_apply_apply _ _⟩

theorem rect_length (m l : ℕ) : (rectangles m l).length = Fintype.card (RectIdx m l) := by
  simp [rectangles,RectIdx]

def reduceAll (x : Entries z) (w : ℕ) :=
  let seed : RectIdx z.m z.l := fun _ => ⟨0,by positivity⟩
  let scores := scoreRun x w
  let a := reduce w (fun i j => cmp w (scores i).1 (scores j).1) seed (rectangles z.m z.l)
  ((scores a.1).1, (sum scores).2 + a.2)

theorem reduceAll_eq (h : Exact k σ x w) :
    (reduceAll x w).1 = valueTag z k σ := by
  let f := scoreTag z k σ
  let seed : RectIdx z.m z.l := fun _ => ⟨0,by positivity⟩
  let test := fun i j => cmp w (f i) (f j)
  let R := fun i j => f i ≤ f j
  have hc (i j) : if test i j then R i j else R j i := by
    simp only [test,cmp_spec w (f i) (f j) (h.score i) (h.score j), R]
    split
    · assumption
    · exact le_of_not_ge ‹_›
  have ht := reduce_min w test seed R (fun _ _ _ => le_trans) (fun _ => le_rfl) hc
    (rectangles z.m z.l)
  simp only [reduceAll,score_eq h]
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun i _ => ht i (rect_mem i))
  · exact Finset.inf'_le _ (Finset.mem_univ _)

theorem reduceAll_cost (x : Entries z) (w : ℕ) :
    (reduceAll x w).2 = Fintype.card (RectIdx z.m z.l) * (scorePrice z w + price w) := by
  simp [reduceAll, sum_eq, score_cost, reduce_price, rect_length, mul_add]



theorem price_bound (n : ℕ) (hn : 0 < n) : price (width n) ≤ 2^17*n^2 := by
  simp only [price, width, schoolCost, scanCost, repeatCost_eq]
  nlinarith [show n ≤ n^2 by nlinarith]

theorem perRectangle (n : ℕ) (hn : 0 < n) (hi : z.cells ≤ n) (ha : z.actions ≤ n) :
    scorePrice z (width n) + price (width n) ≤ 2^20*n^5 := by
  let P := 2^17*n^2
  have h : price (width n) ≤ P := price_bound n hn
  calc
    _ ≤ n*(n*((n+1)*P) + n*P + P) + P :=
      Nat.add_le_add (Nat.mul_le_mul hi (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.succ_le_succ hi) h))
        (Nat.mul_le_mul ha h)) h)) h
    _ ≤ _ := by
      unfold P
      linarith only [Nat.pow_le_pow_right hn (by decide : 2 ≤ 5),
        Nat.pow_le_pow_right hn (by decide : 3 ≤ 5),
        Nat.pow_le_pow_right hn (by decide : 4 ≤ 5), Nat.zero_le (n^5)]

def evaluate (k σ : ℚ) (p : ℕ) :=
  let x := build k σ p
  let a := reduceAll x (width (scale k σ p))
  (a.1, NoiseFinish.stageCharge k σ p + a.2)

theorem evaluate_value (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    ((evaluate k σ p).1:ℚ) / 2^(3*z.d) = value (adaptiveData z k σ) := by
  intro z
  dsimp only [evaluate]
  rw [reduceAll_eq (build_exact k σ hk hs p), value_tag, mul_div_cancel_right₀ _ (by positivity)]

theorem evaluate_budget (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, (evaluate k σ p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C,hC⟩ := indices_linear k σ hk hs
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  obtain ⟨A,hA⟩ := NoiseFinish.stageCharge_bound k σ hk hs
  let D := A+C^2+20+5*E
  refine ⟨1+D, fun p => ?_⟩
  let z := params k σ p
  let n := scale k σ p
  have ha : z.actions ≤ n := (EffortCost.bounds k σ p).2.2.2.2
  have hi : z.cells ≤ n :=
    (CellCost.parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  have hr : Fintype.card (RectIdx z.m z.l) ≤ 2^(C^2*(p+1)^2) := by
    rw [Search.rectangle_count, ← mul_pow, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (hC p).1 (hC p).2)
  have hb : (reduceAll (build k σ p) (width n)).2 ≤ 2^(D*(p+1)^2) := by
    rw [reduceAll_cost]
    calc
      _ ≤ 2^(C^2*(p+1)^2) * (2^20*n^5) :=
        Nat.mul_le_mul hr (perRectangle n (scale_pos k σ p) hi ha)
      _ ≤ 2^(C^2*(p+1)^2) * (2^20*(2^(E*(p+1)))^5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE p) _))
      _ = (2:ℕ)^(C^2*(p+1)^2+(20+E*(p+1)*5)) := by rw [pow_add, pow_add, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        unfold D
        nlinarith [Nat.zero_le (E*p^2), Nat.zero_le (A*(p+1)^2)])
  have hs' := (hA p).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right ((p+1)^2) (show A ≤ D by unfold D; omega)))
  calc
    _ ≤ 2^(D*(p+1)^2) + 2^(D*(p+1)^2) := Nat.add_le_add hs' hb
    _ = 2^(1+D*(p+1)^2) := by rw [pow_add, pow_one, two_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      rw [add_mul 1 D,one_mul]
      exact Nat.add_le_add_right (Nat.one_le_pow _ _ (by omega)) _)

end Witsenhausen.Numeric.ScoreExecution


