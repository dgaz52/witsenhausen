module

public import Witsenhausen.PrefixCost
public import Witsenhausen.TableStorage

@[expose] public section

/-!
# Charged table transfers

In this random access model a tag read uses the flattened address of
TableStorage. A row array and a score array are each written once per
reduction. Each comparison reads two array elements, and selection reads
the winner once more. The input tables are repopulated on each pass.
Control registers, scratch space within arithmetic primitives and runtime
array metadata are outside this traffic count.
-/

namespace Witsenhausen.Numeric.TableTraffic
open ScoreExecution TableStorage Bits

structure Job (α : Type) where
  value : α
  reads : ℕ
  writes : ℕ

def collect {α β : Type} [Fintype α] (f : α → Job β) : Job (α → β) :=
  ⟨fun i => (f i).value, ∑ i, (f i).reads, ∑ i, (f i).writes⟩

def populate (k σ : ℚ) (p : ℕ) : Job (Store (params k σ p)) :=
  ⟨store k σ p,0,(store k σ p).words.size⟩

variable {z : Params}

def load (s : Store z) (n : ℕ) (x : Index z) : Job ℕ :=
  let i := offset (indexWidth z n) x
  ⟨if h : i < s.words.size then (s.words[i]'h).toNat else 0,1,0⟩

theorem load_exact (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ)
    (x : Index (params k σ p)) :
    (load (store k σ p) (scale k σ p) x).value = entry (build k σ p) x := by
  obtain ⟨_,h,he⟩ := indexed_lookup k σ hk hs p x
  dsimp only [load]
  rw [dite_eq_left h]
  exact he

def row (s : Store z) (n : ℕ) (r : RectIdx z.m z.l) (i : Fin z.cells)
    (j : Fin z.actions) : Job ℕ :=
  let a := load s n (.inr (.inl (i,j)))
  let b := collect fun q : Fin z.cells =>
    let u := load s n (.inl q)
    let v := load s n (.inr (.inr (r,j,q)))
    Job.mk (school (width n) u.value v.value) (u.reads+v.reads) (u.writes+v.writes)
  ⟨school (width n) a.value (2^z.d) + ∑ q, b.value q, a.reads+b.reads, a.writes+b.writes⟩

def choice (s : Store z) (n : ℕ) (r : RectIdx z.m z.l) (i : Fin z.cells) :
    Job (Fin z.actions × ℕ) :=
  let a := collect (row s n r i)
  let l := List.finRange z.actions
  let c := reduce (width n) (choose (width n) a.value)
    (⟨0, by unfold Params.actions; omega⟩ : Fin z.actions) l
  ⟨(c.1,a.value c.1),a.reads+2*l.length+1,a.writes+z.actions⟩

def score (s : Store z) (n : ℕ) (r : RectIdx z.m z.l) : Job ℕ :=
  let a := collect fun i : Fin z.cells =>
    let u := load s n (.inl i)
    let v := choice s n r i
    Job.mk (school (width n) u.value v.value.2) (u.reads+v.reads) (u.writes+v.writes)
  ⟨∑ i, a.value i,a.reads,a.writes⟩

def minimum (s : Store z) (n : ℕ) : Job ℕ :=
  let seed : RectIdx z.m z.l := fun _ => ⟨0,by positivity⟩
  let a := collect (score s n)
  let l := rectangles z.m z.l
  let c := reduce (width n) (fun i j => cmp (width n) (a.value i) (a.value j)) seed l
  ⟨a.value c.1,a.reads+2*l.length+1,a.writes+l.length⟩

def passJob (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l) :=
  let a := populate k σ p
  let n := scale k σ p
  let b := minimum a.value n
  let c := score a.value n r
  Job.mk (b.value,c.value) (a.reads+b.reads+c.reads) (a.writes+b.writes+c.writes)

variable {s : Store z} {n : ℕ} {x : Entries z}

theorem row_eq (h : ∀ i, (load s n i).value = entry x i) (r : RectIdx z.m z.l)
    (i : Fin z.cells) (j : Fin z.actions) :
    (row s n r i j).value = (rowRun x (width n) r i j).1 := by
  simp only [row,collect,h,entry,rowRun,sum_eq,product,Prod.fst_add]

theorem choice_eq (h : ∀ i, (load s n i).value = entry x i) (r : RectIdx z.m z.l)
    (i : Fin z.cells) :
    (choice s n r i).value = ((best x (width n) r i).1,(best x (width n) r i).2.1) := by
  simp only [choice,collect,row_eq h,best]

theorem score_eq (h : ∀ i, (load s n i).value = entry x i) (r : RectIdx z.m z.l) :
    (score s n r).value = (scoreRun x (width n) r).1 := by
  simp only [score,collect,choice_eq h,h,entry,scoreRun,sum_eq,product]

theorem minimum_eq (h : ∀ i, (load s n i).value = entry x i) :
    (minimum s n).value = (reduceAll x (width n)).1 := by
  simp only [minimum,collect,score_eq h,reduceAll]

theorem passJob_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    ∀ r, (passJob k σ p r).value = (ScoreBits.valueTag z k σ, ScoreBits.scoreTag z k σ r) := by
  intro z r
  have h := load_exact k σ hk hs p
  have he := build_exact k σ hk hs p
  dsimp only [passJob,populate]
  rw [minimum_eq h,score_eq h,reduceAll_eq he,ScoreExecution.score_eq he]

def transfers (z : Params) :=
  let R := Fintype.card (RectIdx z.m z.l)
  let rd := z.cells * (1 + (z.actions * (1 + z.cells*2) + 2*z.actions + 1))
  let wr := z.cells * z.actions
  (R*rd + 2*R + 1 + rd) + (length z + (R*wr + R) + wr)

theorem passJob_count (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ r, (passJob k σ p r).reads + (passJob k σ p r).writes = transfers z := by
  intro z r
  simp [passJob,populate,minimum,score,choice,row,load,collect,
    rect_length,transfers,Store.size,z]


theorem count_bound (z : Params) (n : ℕ) (hn : 0 < n)
    (hi : z.cells ≤ n) (ha : z.actions ≤ n) :
    transfers z ≤ Fintype.card (RectIdx z.m z.l) * (32*n^3) := by
  let R := Fintype.card (RectIdx z.m z.l)
  have hr : 1 ≤ R := by unfold R; rw [Search.rectangle_count]; exact Nat.one_le_two_pow
  let rd := n * (1 + (n * (1 + n*2) + 2*n + 1))
  have h₁ : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have h₂ : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have h₃ : n^3 ≤ R*n^3 := Nat.le_mul_of_pos_left _ hr
  have h₄ : R ≤ R*n := Nat.le_mul_of_pos_right _ hn
  have h₅ := Nat.mul_le_mul_left R h₁
  have h₆ := Nat.mul_le_mul_left R h₂
  calc
    transfers z ≤ (R*rd + 2*R + 1 + rd) +
        (n + (n*n + R*(n*n)) + (R*(n*n) + R) + n*n) := by
      unfold transfers rd
      rw [length_eq]
      dsimp only
      gcongr
    _ ≤ _ := by
      change _ ≤ R * (32*n^3)
      unfold rd
      linarith only [hn,h₁,h₂,h₃,h₄,h₅,h₆]

/-- Address and payload registers can hold a flattened index or a score.
Each transfer pays for two products per rectangle digit, two additional
stride products, and scans for the address arithmetic and word copy. -/
def register (z : Params) (n : ℕ) := indexWidth z n + width n
def fee (z : Params) (n : ℕ) := 4*(z.m+5)*price (register z n)

theorem fee_bound (z : Params) (n : ℕ) (hn : 0 < n) (hm : z.m ≤ n) (hl : z.l ≤ n) :
    fee z n ≤ 2^22*n^5 := by
  let w := register z n
  have h₀ : 0 < w := by unfold w register width; omega
  have h : w ≤ 48*n^2 := by
    have h' := Nat.mul_le_mul hl (Nat.succ_le_succ hm)
    unfold w register indexWidth width
    nlinarith
  have hp : price w ≤ 64*w^2 := by
    simp only [price,schoolCost,scanCost,repeatCost_eq]
    nlinarith
  calc
    _ ≤ 24*n*(64*(48*n^2)^2) := Nat.mul_le_mul (by omega)
      (hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))
    _ = 3538944*n^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

def stagePrice (k σ : ℚ) (p : ℕ) :=
  let z := params k σ p
  transfers z * fee z (scale k σ p)

theorem pass_price (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    ∀ r, ((passJob k σ p r).reads + (passJob k σ p r).writes) *
      fee z (scale k σ p) = stagePrice k σ p := by
  intro z r
  rw [passJob_count k σ p r]
  rfl

theorem stage_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ A : ℕ, ∀ p, stagePrice k σ p ≤ 2^(A*(p+1)^2) := by
  obtain ⟨C,hC⟩ := indices_linear k σ hk hs
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  refine ⟨C^2+27+8*E,fun p => ?_⟩
  let z := params k σ p
  let n := scale k σ p
  have hn : 0 < n := scale_pos k σ p
  have ha : z.actions ≤ n := (EffortCost.bounds k σ p).2.2.2.2
  have hi : z.cells ≤ n :=
    (CellCost.parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  obtain ⟨hm,hl⟩ := NoiseCost.rect_bounds k σ p
  have hr : Fintype.card (RectIdx z.m z.l) ≤ 2^(C^2*(p+1)^2) := by
    rw [Search.rectangle_count, ← mul_pow, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (hC p).1 (hC p).2)
  calc
    _ ≤ (Fintype.card (RectIdx z.m z.l) * (32*n^3)) * (2^22*n^5) :=
      Nat.mul_le_mul (count_bound z n hn hi ha) (fee_bound z n hn hm hl)
    _ = Fintype.card (RectIdx z.m z.l) * (2^27*n^8) := by ring
    _ ≤ 2^(C^2*(p+1)^2) * (2^27*(2^(E*(p+1)))^8) :=
      Nat.mul_le_mul hr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE p) _))
    _ = (2:ℕ)^(C^2*(p+1)^2+(27+E*(p+1)*8)) := by rw [pow_add,pow_add,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le (E*p^2)])

def check (k σ : ℚ) (p i q : ℕ) :=
  let r := (PrefixCost.extract (adaptiveStage k σ) p q i).1
  let u := passJob k σ q r
  if q=0 then true else SearchExecution.accept (width (scale k σ q)) q
    (params k σ q).d u.value.2 u.value.1

theorem check_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p i q : ℕ) :
    check k σ p i q = (PrefixCost.test k σ p i q).1 := by
  let r : RectIdx (params k σ q).m (params k σ q).l :=
    (PrefixCost.extract (adaptiveStage k σ) p q i).1
  have he := passJob_eq k σ hk hs q r
  have h := build_exact k σ hk hs q
  change (if q = 0 then true else SearchExecution.accept _ _ _
    (passJob k σ q r).value.2 (passJob k σ q r).value.1) =
    (if q = 0 then true else (SearchExecution.probe k σ q r).1)
  rw [he]
  dsimp only [SearchExecution.probe,evaluate]
  rw [ScoreExecution.score_eq h,reduceAll_eq h]

def perVisit (k σ : ℚ) (p : ℕ) := ∑ q ∈ Finset.range (p+1), stagePrice k σ q

def visit (k σ : ℚ) (p i : ℕ) :=
  let w := (PrefixCost.setup (adaptiveStage k σ) p).1
  ((List.range (p+1)).all (check k σ p i),
    SearchExecution.costPerVisit k σ p + (p+1)*PrefixCost.fee w + perVisit k σ p)

def route (k σ : ℚ) (p : ℕ) :=
  let L := (PrefixCost.setup (adaptiveStage k σ) p).2.1
  SearchExecution.scan (visit k σ p) 0 (2^L)

theorem route_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let prev := PrefixCost.route k σ p
    route k σ p = (prev.1,prev.2+(counted k σ p).2*perVisit k σ p) := by
  let a := adaptiveStage k σ
  let L := maxH (RationalTables.horizon a) p
  let f := fun i => (List.range (p+1)).all (fun q => integerTest k σ q (natToBits L i))
  have he (i : ℕ) : visit k σ p i =
      (f i,SearchExecution.costPerVisit k σ p + (p+1)*PrefixCost.fee (PrefixCost.width a p) +
        perVisit k σ p) := by
    rw [visit,funext (check_eq k σ hk hs p i), PrefixCost.setup_eq]
    apply Prod.ext
    · apply Bool.eq_iff_iff.mpr
      simp only [f,List.all_eq_true]
      exact forall_congr' fun q => forall_congr' fun hq =>
        iff_of_eq (congrArg (· = true)
          (PrefixCost.test_spec k σ hk hs p i q (Nat.le_of_lt_succ (List.mem_range.mp hq))).1)
    · rfl
  simp only [route,PrefixCost.setup_eq,funext he,PrefixCost.route_eq k σ hk hs p,counted]
  rw [SearchExecution.scan_eq f]
  rw [mul_add]
  rfl

def output (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l) :
    SearchExecution.Encoded (params k σ p) :=
  let s := store k σ p
  let n := scale k σ p
  ⟨(minimum s n).value, r, fun i => (choice s n r i).value.1⟩

theorem output_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ)
    (r : RectIdx (params k σ p).m (params k σ p).l) :
    output k σ p r = (SearchExecution.emit k σ p r).1 := by
  have h := load_exact k σ hk hs p
  simp only [output,minimum_eq h,choice_eq h,SearchExecution.emit,evaluate]

def execute (k σ : ℚ) (p : ℕ) :=
  let a := adaptiveStage k σ
  let u := PrefixCost.setup a p
  let s := route k σ p
  let i := if s.1 < 2^u.2.1 then s.1 else 0
  let r := PrefixCost.extract a p p i
  let b := output k σ p r.1
  let deg := ∑ q ∈ Finset.range (p+1), (SetupCost.setup (params k σ q)).2
  let arithmetic := (evaluate k σ p).2 + scorePrice (params k σ p) (width (scale k σ p))
  (b,s.2+arithmetic+deg+u.2.2+PrefixCost.fee u.1+stagePrice k σ p)

def traffic (k σ : ℚ) (p : ℕ) :=
  (counted k σ p).2 * perVisit k σ p + stagePrice k σ p

theorem execute_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let e := PrefixCost.execute k σ p
    execute k σ p = (e.1,e.2+traffic k σ p) := by
  simp only [execute,route_eq k σ hk hs p,PrefixCost.execute,traffic]
  apply Prod.ext
  · exact output_eq k σ hk hs p _
  · let a := adaptiveStage k σ
    let L := (PrefixCost.setup a p).2.1
    let j := (PrefixCost.route k σ p).1
    let r : RectIdx (params k σ p).m (params k σ p).l :=
      (PrefixCost.extract a p p (if j < 2^L then j else 0)).1
    have he := score_cost (build k σ p) (width (scale k σ p)) r
    dsimp only [SearchExecution.emit]
    rw [← he]
    unfold r j L a
    ring

theorem traffic_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, traffic k σ p ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C,hC⟩ := dimensions_bound k σ hk hs
  obtain ⟨A,hA⟩ := stage_bound k σ hk hs
  refine ⟨(C^2+1)+(1+A), fun p => ?_⟩
  let m := (p+1)^2
  have hm : 0 < m := by unfold m; positivity
  have hp : p+1 ≤ 2^m := (Nat.lt_two_pow_self (n:=p+1)).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold m; nlinarith))
  have hv : (counted k σ p).2+1 ≤ 2^((C^2+1)*m) := by
    have h := (visits_bound k σ p).trans (Nat.pow_le_pow_right (by decide) (hC p).1)
    calc
      _ ≤ 2^(C^2*m)+2^(C^2*m) := Nat.add_le_add h Nat.one_le_two_pow
      _ = 2^(C^2*m+1) := by rw [pow_succ 2 (C^2*m),mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [add_mul _ 1,one_mul]; omega)
  have hu : perVisit k σ p ≤ 2^((1+A)*m) := by
    calc
      _ ≤ ∑ _q ∈ Finset.range (p+1), 2^(A*m) :=
        Finset.sum_le_sum fun q hq => (hA q).trans (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Finset.mem_range.mp hq) _)))
      _ = (p+1)*2^(A*m) := by simp
      _ ≤ 2^m*2^(A*m) := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [add_mul 1 A,one_mul,pow_add]
  have hl : stagePrice k σ p ≤ perVisit k σ p :=
    Finset.single_le_sum (f := stagePrice k σ) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self p))
  calc
    _ ≤ ((counted k σ p).2+1)*perVisit k σ p := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add le_rfl hl
    _ ≤ 2^((C^2+1)*m)*2^((1+A)*m) := Nat.mul_le_mul hv hu
    _ = _ := by rw [add_mul (C^2+1) (1+A),pow_add]

/-- Correct decoded answer and combined padded bit charge. The new charge
covers address arithmetic and transfers for the three tag regions and
intermediate row and score arrays. This model assumes stage parameters
are supplied and excludes scratch storage inside arithmetic primitives,
degree-cache traffic, general branching, allocation and display conversion. -/
theorem solver_with_traffic (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p,
      SearchExecution.decode (execute k σ p).1 = solve k σ p ∧
      (execute k σ p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨A,hA⟩ := PrefixCost.solver_with_prefixes k σ hk hs
  obtain ⟨B,hB⟩ := traffic_bound k σ hk hs
  refine ⟨A+B+1, fun p => ?_⟩
  rw [execute_eq k σ hk hs p]
  refine ⟨(hA p).1,?_⟩
  have ha := (hA p).2.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (show A ≤ A+B by omega)))
  have hb := (hB p).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (show B ≤ A+B by omega)))
  calc
    _ ≤ 2^((A+B)*(p+1)^2) + 2^((A+B)*(p+1)^2) := Nat.add_le_add ha hb
    _ = 2^((A+B)*(p+1)^2+1) := by rw [pow_succ 2 ((A+B)*(p+1)^2),mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      rw [add_mul _ 1,one_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _)

end Witsenhausen.Numeric.TableTraffic
