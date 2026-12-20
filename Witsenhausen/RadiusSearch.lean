module

public import Witsenhausen.RadiusCost

@[expose] public section

namespace Witsenhausen.Numeric.RadiusCost
open Bits Bits.Formula CellCost EffortCost MeshCost
variable {n B p j t : ℕ} {K U : Formula n}
set_option maxRecDepth 240

def expr (hn : 6 ≤ n) (K U : Formula n) (B p t : ℕ) :=
  let a := node .times (node .times (lit hn 3) K) (power hn U 2)
  let b := node .plus a (node .times (lit hn 2) (risk hn B))
  let c := node .plus b (node .times (lit hn 54) (power hn (lit hn t) 2))
  let d := node .plus c (node .times (lit hn 6) (power hn (lit hn B) 2))
  node .quotient (node .plus d (lit hn 36)) (tol hn p)

structure Valid (K U : Formula n) (B p : ℕ) : Prop where
  big : 128 ≤ n
  hK : K.size = 1
  hU : U.size = 1
  hk : 0 < K.eval.value
  hs : 0 < U.eval.value
  hb : B ≤ n
  hp : p ≤ n
  hj : ∀ j, 1 ≤ j → j ≤ depth (ratio K.eval.value U.eval.value B p 1)+3 →
    j ≤ n ∧ actionCutoff K.eval.value U.eval.value B (2*j) ≤ n

theorem Valid.six (h : Valid K U B p) : 6 ≤ n := le_trans (by decide) h.big

theorem expr_spec (h : Valid K U B p) (t : ℕ) (ht : t ≤ n) :
    (expr h.six K U B p t).eval.value = tailFactor K.eval.value U.eval.value B t / tolerance p ∧
    (expr h.six K U B p t).size ≤ formulaSlots n := by
  have hn := h.big
  have hb := h.hb
  constructor
  · simp only [expr,eval,Op.run,Word.mul_value,Word.add_value,Word.div_value,power_value,
      tol_value h.six h.big,risk_value h.six hb,tailFactor,
      lit_value h.six 3 (by omega),lit_value h.six 2 (by omega),lit_value h.six 54 (by omega),
      lit_value h.six t (by omega),lit_value h.six 6 (by omega),lit_value h.six B (by omega),
      lit_value h.six 36 (by omega),Nat.cast_ofNat]
  · simp only [expr,risk,tol,size,power_size,lit_size,h.hK,h.hU]
    linarith only [SetupCost.reserve h.six,h.hp,hn,Nat.zero_le (n^2)]

def cost (n : ℕ) := 3*slotCost n + n*(6*slotCost n)

def probe (hn : 6 ≤ n) (K U : Formula n) (B p j : ℕ) :=
  let a := cut hn K U B j
  let b := expr hn K U B p a.1
  tested b (power hn (lit hn 2) (j^2)) a.2

theorem probe_spec (h : Valid K U B p) (hj : 1 ≤ j)
    (hj' : j ≤ depth (ratio K.eval.value U.eval.value B p 1)+3) :
    (probe h.six K U B p j).1 = decide (ratio K.eval.value U.eval.value B p j < 2^(j^2)) ∧
    (probe h.six K U B p j).2 ≤ cost n := by
  obtain ⟨hl,ht⟩ := h.hj j hj hj'
  obtain ⟨ha,hb⟩ := cut_spec h.six K U h.hK h.hU h.hk h.hs h.hb hl ht
  obtain ⟨he,hf⟩ := expr_spec h _ ht
  have hd : (power h.six (lit h.six 2) (j^2)).size ≤ formulaSlots n := by
    simp only [power_size,lit_size]
    linarith only [SetupCost.reserve h.six,Nat.pow_le_pow_left hl 2,Nat.zero_le n,Nat.zero_le (n^2)]
  obtain ⟨hv,hc⟩ := smaller_spec h.six _ _ hf hd
  rw [he,power_value,lit_value h.six 2 (by omega),Nat.cast_ofNat] at hv
  dsimp only [probe,tested]
  rw [ha]
  exact ⟨hv,Nat.add_le_add hc hb⟩

def scan (hn : 6 ≤ n) (K U : Formula n) (B p : ℕ) :=
  let a := cut hn K U B 1
  let d := depthRun (expr hn K U B p a.1)
  let x := search (probe hn K U B p) 1 (d.1+2)
  (x.1,a.2+d.2+x.2)

theorem scan_spec (h : Valid K U B p) :
    let f := fun j => decide (ratio K.eval.value U.eval.value B p j < 2^(j^2))
    let d := depth (ratio K.eval.value U.eval.value B p 1)
    Bound (scan h.six K U B p) (first f 1 (d+2)) (cost n + n*cost n) := by
  intro f d
  have hcap (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 1+(d+2)) : i ≤ d+3 := by omega
  obtain ⟨hl,ht⟩ := h.hj 1 le_rfl (by omega)
  obtain ⟨ha,hb⟩ := cut_spec h.six K U h.hK h.hU h.hk h.hs h.hb hl ht
  obtain ⟨he,hf⟩ := expr_spec h _ ht
  obtain ⟨hv,hc⟩ := depthRun_spec h.six _ hf
  rw [he] at hv
  obtain ⟨hx,hy⟩ := search_spec (probe h.six K U B p) f 1 (d+2) (cost n)
    (fun i hi hi' => probe_spec h hi (hcap i hi hi'))
  have hdn : d+2 ≤ n := (Nat.le_succ _).trans (h.hj (d+3) (by omega) le_rfl).1
  dsimp only [scan,Bound]
  rw [ha,hv]
  refine ⟨hx,Nat.add_le_add ?_ (hy.trans (Nat.mul_le_mul_right _ hdn))⟩
  unfold cost
  omega

structure Result where
  R : ℕ
  T : ℕ
  price : ℕ

def execute (hn : 6 ≤ n) (K U : Formula n) (B p : ℕ) :=
  let r := scan hn K U B p
  let a := cut hn K U B r.1
  Result.mk (2*r.1) a.1 (r.2+a.2)

def Correct (x : Result) (k σ : ℚ) (B p n : ℕ) :=
  x.R = radius k σ B p ∧ x.T = actionCutoff k σ B (radius k σ B p) ∧
  x.price ≤ (n+2)*cost n

theorem execute_spec (h : Valid K U B p) :
    Correct (execute h.six K U B p) K.eval.value U.eval.value B p n := by
  let f := fun j => decide (ratio K.eval.value U.eval.value B p j < 2^(j^2))
  let d := depth (ratio K.eval.value U.eval.value B p 1)
  obtain ⟨hr,hc⟩ := scan_spec h
  obtain ⟨hl,hu,_,_⟩ := first_spec f 1 (d+2)
  obtain ⟨hj,ht⟩ := h.hj _ hl (by rw [show d+3 = 1+(d+2) by omega]; exact hu)
  obtain ⟨ha,hb⟩ := cut_spec h.six K U h.hK h.hU h.hk h.hs h.hb hj ht
  dsimp only [Correct,execute]
  rw [hr]
  refine ⟨rfl,ha,(Nat.add_le_add hc hb).trans ?_⟩
  have : n*(6*slotCost n) ≤ cost n := Nat.le_add_left _ _
  rw [add_mul]
  omega

def seed (k σ : ℚ) (B : ℕ) :=
  128 + inputSize k σ + B + depth (ratio k σ B 0 1) + 3 + actionCutoff k σ B 2

def width (k σ : ℚ) (B p : ℕ) := (seed k σ B + p)^2

theorem width_bounds (k σ : ℚ) (B p : ℕ) :
    let n := width k σ B p
    128 ≤ n ∧ k.num.natAbs + k.den ≤ n ∧ σ.num.natAbs + σ.den ≤ n ∧ B ≤ n ∧ p ≤ n := by
  have h : seed k σ B + p ≤ width k σ B p := Nat.le_self_pow (by decide) _
  unfold seed inputSize at h
  dsimp only
  omega

theorem cap (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B p j : ℕ)
    (hj : 1 ≤ j) (hj' : j ≤ depth (ratio k σ B p 1)+3) :
    j ≤ width k σ B p ∧ actionCutoff k σ B (2*j) ≤ width k σ B p := by
  have hf : ratio k σ B p 1 = ratio k σ B 0 1 * 2^p := by
    unfold ratio tolerance
    simp only [pow_zero, div_eq_mul_inv, one_mul, inv_inv, mul_one, mul_assoc]
  have hd : depth (ratio k σ B p 1) ≤ depth (ratio k σ B 0 1) + p := by
    rw [depth_spec, hf, pow_add]
    exact mul_lt_mul_of_pos_right ((depth_spec _ _).mp le_rfl) (by positivity)
  have hjn : j ≤ seed k σ B + p := by unfold seed; omega
  refine ⟨hjn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _), (cutoff_scale k σ hk hs B j hj).trans ?_⟩
  rw [width,sq]
  exact Nat.mul_le_mul hjn (by unfold seed; omega)

def run (k σ : ℚ) (B p : ℕ) :=
  let h := width_bounds k σ B p
  execute (le_trans (by decide) h.1) (input k h.2.1) (input σ h.2.2.1) B p

theorem run_spec (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B p : ℕ) :
    Correct (run k σ B p) k σ B p (width k σ B p) := by
  let h := width_bounds k σ B p
  have hv : Valid (input k h.2.1) (input σ h.2.2.1) B p := by
    refine ⟨h.1,rfl,rfl,?_,?_,h.2.2.2.1,h.2.2.2.2,?_⟩
    · rwa [input_value]
    · rwa [input_value]
    · rw [input_value,input_value]
      exact cap k σ hk hs B p
  have he := execute_spec hv
  rw [input_value,input_value] at he
  exact he

theorem price_bound (n : ℕ) (hn : 0 < n) :
    (n+2)*cost n ≤ 2^159*n^29 := by
  have hc : cost n ≤ 9*n*slotCost n := by
    unfold cost
    rw [← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ 3*n*(9*n*(2^154*n^27)) := Nat.mul_le_mul (by omega)
      (hc.trans (Nat.mul_le_mul_left _ (slotCost_bound n hn)))
    _ = 27*2^154*n^29 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem run_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (B : ℕ) :
    ∃ C : ℕ, ∀ p, (run k σ B p).price ≤ C*(p+1)^58 := by
  let a := seed k σ B
  refine ⟨2^159*a^58,fun p => ?_⟩
  have ha : 1 ≤ a := by unfold a seed; omega
  have hw : a + p ≤ a*(p+1) := by
    rw [mul_add,mul_one]
    have := Nat.mul_le_mul_right p ha
    omega
  have hn := (width_bounds k σ B p).1
  refine (run_spec k σ hk hs B p).2.2.trans ((price_bound _ (by omega)).trans ?_)
  rw [width,← pow_mul]
  calc
    _ ≤ 2^159*(a*(p+1))^58 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = _ := by rw [mul_pow a,mul_assoc]

end Witsenhausen.Numeric.RadiusCost
