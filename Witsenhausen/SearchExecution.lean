module

public import Witsenhausen.ScoreExecution

@[expose] public section

/-!
# Charged cumulative prefix search and exact finite answer

During a prefix visit, recompute the integer table minimum and candidate
score at every stage, including stage zero. The scan stops at its first
success. The final pass emits a cost tag, a rectangle and action indices.
The charge covers padded arithmetic on supplied stage schedules and degrees.
Indexing, bit extraction, memory, control flow, and converting these encoded
outputs to rational displays are separate.
-/

namespace Witsenhausen.Numeric.SearchExecution
open ScoreExecution ScoreBits RationalTables Bits

def accept (w p d a b : ℕ) :=
  cmp w (school w a (2^(p+2))) (school w b (2^(p+2)) + 2^(3*d))

theorem accept_spec {p n d a b : ℕ} (hp : p ≤ n) (hd : d ≤ n)
    (ha : a ≤ 2^(5*(2*n)+1)) (hb : b ≤ 2^(5*(2*n)+1)) :
    accept (width n) p d a b = decide (a*2^(p+2) ≤ b*2^(p+2) + 2^(3*d)) := by
  have hm : 2^(p+2) < (2:ℕ)^width n :=
    Nat.pow_lt_pow_right (by decide) (by unfold width; omega)
  let m := 5*(2*n)+1+(p+2)
  have h (x : ℕ) (hx : x ≤ 2^(5*(2*n)+1)) : x*2^(p+2) ≤ 2^m := by
    unfold m
    rw [pow_add 2 (5*(2*n)+1)]
    exact Nat.mul_le_mul_right _ hx
  have h₁ := h a ha
  have h₂ := h b hb
  have h₃ : 2^(3*d) ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  have h₄ : 2^(m+1) < (2:ℕ)^width n :=
    Nat.pow_lt_pow_right (by decide) (by unfold m width; omega)
  rw [pow_succ] at h₄
  unfold accept
  rw [school_eq _ _ _ hm, school_eq _ _ _ hm]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact cmp_spec _ _ _ (by omega) (by omega)

def probe (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l) :=
  let z := params k σ p
  let w := width (scale k σ p)
  let a := scoreRun (build k σ p) w r
  let b := evaluate k σ p
  (accept w p z.d a.1 b.1, b.2 + a.2 + 2*price w)

theorem probe_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    ∀ r, (probe k σ p r).1 = passTag z k σ p r := by
  intro z r
  let n := scale k σ p
  have hd : z.d ≤ n := (EffortCost.bounds k σ p).2.2.1
  have hp : p ≤ n := by
    have h : n = coreSize k σ p + z.nu + z.nt + degreeMax z := rfl
    have h' : p ≤ coreSize k σ p := by unfold coreSize; dsimp only; omega
    omega
  have hi : z.cells ≤ n :=
    (CellCost.parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  have hx := (cap_bits z (M:=2^(2*z.d)) (2*n) (by omega)
    (hi.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
    (Nat.pow_le_pow_right (by decide) (by omega))).2
  have h := build_exact k σ hk hs p
  dsimp only [probe, evaluate]
  rw [ScoreExecution.score_eq h, reduceAll_eq h]
  exact accept_spec hp hd ((score_bound _ _ _ h.cap r).trans hx)
    ((value_bound _ _ _ h.cap).trans hx)

def visitPrice (k σ : ℚ) (p : ℕ) :=
  let z := params k σ p
  let w := width (scale k σ p)
  (evaluate k σ p).2 + scorePrice z w + 2*price w

theorem probe_price (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l) :
    (probe k σ p r).2 = visitPrice k σ p := by
  simp only [probe, score_cost, visitPrice]

theorem visitPrice_le (k σ : ℚ) (p : ℕ) :
    visitPrice k σ p ≤ 3*(evaluate k σ p).2 := by
  let z := params k σ p
  let w := width (scale k σ p)
  have hn : 1 ≤ Fintype.card (RectIdx z.m z.l) := by
    rw [Search.rectangle_count]
    exact Nat.one_le_two_pow
  have h := Nat.mul_le_mul_right (scorePrice z w + price w) hn
  rw [one_mul] at h
  dsimp only [visitPrice, evaluate]
  rw [reduceAll_cost]
  unfold z w at h
  omega

def test (k σ : ℚ) (p : ℕ) (s : ℕ → Bool) :=
  let a := probe k σ p ((adaptiveStage k σ p).rect s)
  (if p = 0 then true else a.1, a.2)

theorem test_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) (s : ℕ → Bool) :
    test k σ p s = (integerTest k σ p s, visitPrice k σ p) := by
  dsimp only [test, integerTest]
  let r := (adaptiveStage k σ p).rect s
  exact Prod.ext (congrArg (fun v => if p = 0 then true else v) (probe_eq k σ hk hs p r))
    (probe_price k σ p r)

def loop (f : ℕ → Bool × ℕ) : List ℕ → Bool × ℕ
  | [] => (true,0)
  | p::l =>
    let a := f p
    let b := loop f l
    (a.1 && b.1, a.2+b.2)

theorem loop_eq (f : ℕ → Bool) (g : ℕ → ℕ) (l : List ℕ) :
    loop (fun i => (f i,g i)) l = (l.all f, (l.map g).sum) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [loop, ih]

def scan (f : ℕ → Bool × ℕ) (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,0)
  | n+1 =>
    let b := f a
    if b.1 then (a,b.2) else
    let c := scan f (a+1) n
    (c.1, b.2 + c.2)

theorem scan_eq (f : ℕ → Bool) (c a n : ℕ) :
    scan (fun i => (f i,c)) a n = ((Search.scan f a n).1, (Search.scan f a n).2*c) := by
  induction n generalizing a with
  | zero => simp [scan, Search.scan]
  | succ n ih =>
    simp only [scan, Search.scan, ih]
    split <;> simp [add_mul,Nat.add_comm]


def visit (k σ : ℚ) (p L i : ℕ) :=
  loop (fun q => test k σ q (natToBits L i)) (List.range (p+1))

def costPerVisit (k σ : ℚ) (p : ℕ) :=
  ((List.range (p+1)).map (visitPrice k σ)).sum

theorem visit_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p L i : ℕ) :
    visit k σ p L i =
      ((List.range (p+1)).all (fun q => integerTest k σ q (natToBits L i)), costPerVisit k σ p) := by
  simp only [visit, test_eq k σ hk hs, costPerVisit]
  exact loop_eq (fun q => integerTest k σ q (natToBits L i)) _ _

def route (k σ : ℚ) (p L : ℕ) := scan (visit k σ p L) 0 (2^L)

theorem route_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p L : ℕ) :
    let a := Search.search L p (integerTest k σ)
    route k σ p L = (a.1, a.2 * costPerVisit k σ p) := by
  unfold route Search.search
  rw [funext (visit_eq k σ hk hs p L)]
  exact scan_eq (fun i => (List.range (p+1)).all
    (fun q => integerTest k σ q (natToBits L i))) _ _ _

structure Encoded (z : Params) where
  tag : ℕ
  rectangle : RectIdx z.m z.l
  indices : Fin z.cells → Fin z.actions

def decode {z : Params} (a : Encoded z) : Answer :=
  ⟨(a.tag:ℚ) / 2^(3*z.d), z.B, z.H, z.R, z.m, z.l, a.rectangle,
    List.ofFn fun i => mid z.T (a.indices i)⟩

def emit (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l) :
    Encoded (params k σ p) × ℕ :=
  let a := evaluate k σ p
  let x := build k σ p
  let w := width (scale k σ p)
  let b := scoreRun x w r
  (⟨a.1, r, fun i => (best x w r i).1⟩, a.2 + b.2)

theorem emit_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    ∀ r, decode (emit k σ p r).1 =
      ⟨value (adaptiveData z k σ), z.B,z.H,z.R,z.m,z.l,r,
        List.ofFn fun i => mid z.T (policy (adaptiveData z k σ) r i)⟩ := by
  intro z r
  have he := build_exact k σ hk hs p
  dsimp only [decode, emit]
  rw [evaluate_value k σ hk hs p]
  have hj := funext (fun i => (best_eq he r i).1)
  exact congrArg (fun f : Fin z.cells → Fin z.actions =>
    Answer.mk (value (adaptiveData z k σ)) z.B z.H z.R z.m z.l r
      (List.ofFn fun i => mid z.T (f i))) hj

def execute (k σ : ℚ) (p : ℕ) :=
  let a := adaptiveStage k σ
  let L := maxH (horizon a) p
  let s := route k σ p L
  let index := if s.1 < 2^L then s.1 else 0
  let e := emit k σ p ((a p).rect (natToBits L index))
  (e.1, s.2 + e.2)

theorem execute_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    decode (execute k σ p).1 = solve k σ p := by
  rw [← counted_eq]
  dsimp only [execute, counted]
  rw [route_eq k σ hk hs p]
  exact emit_eq k σ hk hs p _

theorem execute_price (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    let w := width (scale k σ p)
    (execute k σ p).2 = (counted k σ p).2 * costPerVisit k σ p +
      ((evaluate k σ p).2 + scorePrice z w) := by
  dsimp only [execute, counted]
  rw [route_eq k σ hk hs p]
  dsimp only [emit]
  exact congrArg (fun b => (counted k σ p).2 * costPerVisit k σ p + ((evaluate k σ p).2 + b))
    (score_cost (build k σ p) _ _)

theorem visits_price_le (k σ : ℚ) (p : ℕ) :
    costPerVisit k σ p ≤ (p+1) * (3*(maxH (fun q => (evaluate k σ q).2) p)) := by
  let f := fun q => (evaluate k σ q).2
  have h (l : List ℕ) (hl : ∀ i ∈ l, i ≤ p) :
      (l.map (visitPrice k σ)).sum ≤ l.length * (3*maxH f p) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih (fun i hi => hl i (by simp [hi])))
        ((visitPrice_le k σ a).trans (Nat.mul_le_mul_left 3 (Finset.le_sup (f:=f)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl a (by simp)))))))
  simpa only [List.length_range,costPerVisit,f] using h (List.range (p+1))
    (fun i hi => Nat.le_of_lt_succ (List.mem_range.mp hi))


private theorem search_bound (v t s a b p : ℕ)
    (hv : v ≤ 2^(a*(p+1)^2)) (ht : t ≤ (p+1)*(3*2^(b*(p+1)^2)))
    (hs : s ≤ 3*2^(b*(p+1)^2)) :
    v*t+s ≤ 2^((a+b+4)*(p+1)^2) := by
  let m := (p+1)^2
  have h₁ : p+1 ≤ 2^m := (Nat.lt_two_pow_self (n:=p+1)).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold m; nlinarith))
  have h₂ : 3 ≤ (2:ℕ)^(2*m) := (show 3 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by unfold m; nlinarith))
  have h₃ := Nat.mul_le_mul_right (2^(b*m)) h₂
  have h₄ := ht.trans (Nat.mul_le_mul h₁ h₃)
  have h₅ : 0 < 2^(a*m) * 2^m := by positivity
  calc
    _ ≤ 2^(a*m) * (2^m * (2^(2*m) * 2^(b*m))) + 2^(2*m) * 2^(b*m) :=
      Nat.add_le_add (Nat.mul_le_mul hv h₄) (hs.trans h₃)
    _ ≤ 2 * (2^(a*m) * 2^m * (2^(2*m) * 2^(b*m))) := by
      rw [← mul_assoc, two_mul (2^(a*m)*2^m*(2^(2*m)*2^(b*m)))]
      exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ h₅)
    _ = 2^(1 + (a*m + m + (2*m + b*m))) := by simp only [pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      change 1 + (a*m + m + (2*m + b*m)) ≤ (a+b+4)*m
      have h : 0 < m := by unfold m; positivity
      linarith only [h])

theorem execute_budget (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, (execute k σ p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C,hC⟩ := dimensions_bound k σ hk hs
  obtain ⟨D,hD⟩ := evaluate_budget k σ hk hs
  refine ⟨C^2+D+4, fun p => ?_⟩
  have hv := (visits_bound k σ p).trans (Nat.pow_le_pow_right (by decide) (hC p).1)
  have hm : maxH (fun q => (evaluate k σ q).2) p ≤ 2^(D*(p+1)^2) := by
    refine Finset.sup_le fun q hq => (hD q).trans (Nat.pow_le_pow_right (by decide) ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Finset.mem_range.mp hq) _)
  have ht := (visits_price_le k σ p).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm))
  have hb := (visitPrice_le k σ p).trans (Nat.mul_le_mul_left _ (hD p))
  rw [execute_price k σ hk hs p]
  exact search_bound _ _ _ _ _ _ hv ht ((Nat.le_add_right _ _).trans hb)

/-- The arithmetic run yields the whole encoded finite answer, including
the selected rectangle and tie-broken policy. Only the final projection
to the existing rational Answer type uses decode. -/
theorem solver_arithmetic (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, decode (execute k σ p).1 = solve k σ p ∧
      (execute k σ p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨K,h⟩ := execute_budget k σ hk hs
  exact ⟨K, fun p => ⟨execute_eq k σ hk hs p, h p⟩⟩

end Witsenhausen.Numeric.SearchExecution

