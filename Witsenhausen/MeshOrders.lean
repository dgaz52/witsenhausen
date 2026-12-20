module

public import Witsenhausen.MeshCost

@[expose] public section

namespace Witsenhausen.Numeric.MeshCost
open Bits Bits.Formula CellCost EffortCost

variable {n H S W p m : ℕ}
set_option maxRecDepth 200



def Measured (e : Formula n) (y : ℕ) : Prop :=
  (depthRun e).1 = y ∧ (depthRun e).2 ≤ 2*slotCost n

theorem measured (hn : 6 ≤ n) {e : Formula n} {y : ℕ}
    (hs : e.size ≤ formulaSlots n) (hv : depth e.eval.value = y) : Measured e y := by
  obtain ⟨he,hb⟩ := depthRun_spec hn e hs
  exact ⟨he.trans hv,hb⟩

def digitExpr (hn : 6 ≤ n) (H S W p m : ℕ) :=
  node .times (factor hn H S W p m) (normK hn S m)

theorem digitRun_spec (h : Fits n H S W p) (hm : m ≤ n) :
    Measured (digitExpr h.six H S W p m) (digits H S W p m) := by
  obtain ⟨he,hf⟩ := factor_spec h hm
  obtain ⟨hs,_⟩ := norm_bound (S:=S) h.six hm
  let e := node .times (factor h.six H S W p m) (normK h.six S m)
  have hl : e.size ≤ formulaSlots n := by
    simp only [e,size]
    linarith only [hf,hs,SetupCost.reserve h.six,Nat.zero_le n,Nat.zero_le (n^2)]
  refine measured h.six (e:=e) hl ?_
  · unfold digits
    apply congrArg depth
    simp only [e,eval,Op.run,Word.mul_value,he,norm_value h.six h.hS hm,orderFactor]
    rw [div_mul_eq_mul_div]


def meshArg (hn : 6 ≤ n) (K U : Formula n) (p H R T S W m : ℕ) :=
  let N := normK hn S m
  let b := floorB hn H S
  let G := node .plus (node .plus (lit hn 2) (node .quotient N b))
    (node .quotient (node .times N (node .plus N (lit hn H))) (power hn b 2))
  let a := node .plus (lit hn T) (node .times U (lit hn R))
  let E := node .plus
    (node .times (node .times (node .times (lit hn 2) K) a) (node .plus (lit hn 1) U))
    (node .times (node .times (lit hn 2) (lit hn W))
      (node .plus (lit hn 1) (node .times (lit hn 2) G)))
  node .quotient (node .times (lit hn 4) E) (tol hn p)

theorem meshRun_spec (h : Fits n H S W p) (hm : m ≤ n) (K U : Formula n)
    (hK : K.size = 1) (hU : U.size = 1) {R T : ℕ} (hr : R ≤ n) (ht : T ≤ n) :
    Measured (meshArg h.six K U p H R T S W m)
      (meshDepth K.eval.value U.eval.value p H R T S W m) := by
  obtain ⟨hs,_⟩ := norm_bound (S:=S) h.six hm
  let e := meshArg h.six K U p H R T S W m
  have he : e.size ≤ formulaSlots n := by
    simp only [e,meshArg,floorB,tol,size,power_size,lit_size,hK,hU]
    linarith only [hs,SetupCost.reserve h.six,h.exponent,h.hp,Nat.zero_le n,Nat.zero_le (n^2)]
  refine measured h.six he ?_
  have hh := h.hH
  have hw := h.hW
  · unfold meshDepth
    apply congrArg depth
    simp only [meshArg,eval,Op.run,Word.mul_value,Word.add_value,Word.div_value,
      floor_value,norm_value h.six h.hS hm,tol_value h.six h.big,power_value,
      lit_value h.six 1 (by omega),lit_value h.six 2 (by omega),lit_value h.six 4 (by omega),
      lit_value h.six H (by omega),lit_value h.six W (by omega),lit_value h.six T (by omega),
      lit_value h.six R (by omega),Nat.cast_one,Nat.cast_ofNat]



/-- Include construction of the coefficient roots in addition to the
formula traversal and bit-length extraction. -/
def priced (e : Formula n) (roots count : ℕ) :=
  let r := depthRun e
  (r.1,r.2+count*roots)

theorem priced_spec {e : Formula n} {y roots : ℕ} (h : Measured e y)
    (hr : roots ≤ slotCost n) (c : ℕ) :
    (priced e roots c).1 = y ∧ (priced e roots c).2 ≤ (2+c)*slotCost n := by
  rw [add_mul]
  exact ⟨h.1,Nat.add_le_add h.2 (Nat.mul_le_mul_left _ hr)⟩

def tested (e f : Formula n) (roots : ℕ) :=
  let r := smaller e f
  (r.1,r.2+roots)

def TestSpec (r : Bool × ℕ) (u : Bool) (n : ℕ) :=
  r.1 = u ∧ r.2 ≤ 4*slotCost n

theorem test_correct (hn : 6 ≤ n) (e f : Formula n) (a b : ℚ) (roots : ℕ)
    (he : e.size ≤ formulaSlots n) (hf : f.size ≤ formulaSlots n)
    (ha : e.eval.value = a) (hb : f.eval.value = b) (hr : roots ≤ slotCost n) :
    TestSpec (tested e f roots) (decide (a < b)) n := by
  obtain ⟨hv,hc⟩ := smaller_spec hn e f he hf
  rw [ha,hb] at hv
  exact ⟨hv, (Nat.add_le_add hc hr).trans (by rw [← Nat.succ_mul])⟩

def orderTest (hn : 6 ≤ n) (H S W p m : ℕ) :=
  let a := node .times (factor hn H S W p m) (node .plus (lit hn m) (lit hn 2))
  tested a (power hn (lit hn 2) m) (partialK hn S (m+1)).2

theorem test_spec (h : Fits n H S W p) (hm : m ≤ n) :
    TestSpec (orderTest h.six H S W p m)
      (decide (orderFactor H S W p m * ((m:ℚ)+2) < 2^m)) n := by
  obtain ⟨he,hl⟩ := factor_spec h hm
  have hs := SetupCost.reserve h.six
  unfold orderTest
  refine test_correct h.six _ _ _ _ _ ?_ ?_ ?_ ?_ (norm_bound (S:=S) h.six hm).2
  · simp only [size,lit_size]
    linarith only [hl,hs,Nat.zero_le n,Nat.zero_le (n^2)]
  · simp only [power_size,lit_size]
    linarith only [hm,hs,Nat.zero_le n,Nat.zero_le (n^2)]
  · simp only [eval,Op.run,Word.mul_value,Word.add_value,he,
      lit_value h.six m (by omega),lit_value h.six 2 (by omega),Nat.cast_ofNat]
  · simp only [power_value,lit_value h.six 2 (by omega),Nat.cast_ofNat]

def search (test : ℕ → Bool × ℕ) (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,0)
  | k+1 =>
    let b := test a
    if b.1 then (a,b.2) else
      let r := search test (a+1) k
      (r.1,b.2+r.2)

theorem search_spec (test : ℕ → Bool × ℕ) (f : ℕ → Bool) (a k b : ℕ)
    (h : ∀ i, a ≤ i → i ≤ a+k → (test i).1 = f i ∧ (test i).2 ≤ b) :
    (search test a k).1 = first f a k ∧ (search test a k).2 ≤ k*b := by
  induction k generalizing a with
  | zero => simp [search,first]
  | succ k ih =>
    obtain ⟨he,hc⟩ := h a le_rfl (by omega)
    obtain ⟨hi,hj⟩ := ih (a+1) (fun i hlo hhi => h i (by omega) (by omega))
    simp only [search,first,he,Nat.succ_mul]
    split <;> simp only [hi,true_and] <;> omega


end Witsenhausen.Numeric.MeshCost
