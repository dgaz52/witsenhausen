module

public import Witsenhausen.MeshOrders

@[expose] public section

namespace Witsenhausen.Numeric.MeshCost
open Bits Bits.Formula CellCost EffortCost

def Bound (u : ℕ × ℕ) (x cost : ℕ) := u.1 = x ∧ u.2 ≤ cost

def pickOrder (b : ℕ) (d : ℕ × ℕ) (test : ℕ → Bool × ℕ) :=
  let a := search test b (2*d.1+8)
  (a.1,a.2+d.2)

theorem pickOrder_spec (n a b : ℕ) (d : ℕ × ℕ) (t : ℕ → Bool × ℕ) (f : ℕ → Bool)
    (hp : b+(2*a+8) ≤ n) (hd : Bound d a (3*slotCost n))
    (ht : ∀ j ≤ n, TestSpec (t j) (f j) n) :
    Bound (pickOrder b d t) (first f b (2*a+8)) ((4*n+3)*slotCost n) := by
  obtain ⟨he,hc⟩ := search_spec t f b (2*a+8) (4*slotCost n)
    (fun i _ hi => ht i (hi.trans hp))
  dsimp only [pickOrder]
  rw [hd.1]
  have h : (2*a+8)*(4*slotCost n) ≤ 4*n*slotCost n := by
    rw [mul_comm 4 n,mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [add_mul (4*n) 3]
  exact ⟨he,Nat.add_le_add (hc.trans h) hd.2⟩

variable {n H S W p : ℕ}

def factorDepth (hn : 6 ≤ n) (H S W p b : ℕ) :=
  priced (factor hn H S W p b) (partialK hn S (b+1)).2 1

theorem factorDepth_spec (h : Fits n H S W p) {b : ℕ} (hb : b ≤ n) :
    Bound (factorDepth h.six H S W p b) (depth (orderFactor H S W p b)) (3*slotCost n) := by
  obtain ⟨he,hl⟩ := factor_spec h hb
  have ht : (factor h.six H S W p b).size ≤ formulaSlots n :=
    hl.trans ((Nat.mul_le_mul_right _ (by decide : 128 ≤ 2000)).trans (SetupCost.reserve h.six))
  exact priced_spec (measured h.six ht (congrArg depth he)) (norm_bound (S:=S) h.six hb).2 1

def orderRun (hn : 6 ≤ n) (H S W p : ℕ) :=
  let b := 64*(S+1)^2
  pickOrder b (factorDepth hn H S W p b) (orderTest hn H S W p)

theorem order_specification (h : Fits n H S W p) :
    Bound (orderRun h.six H S W p) (order H S W p) ((4*n+3)*slotCost n) := by
  let b := 64*(S+1)^2
  let a := depth (orderFactor H S W p b)
  have hp : b+(2*a+8) ≤ n := h.cap
  exact pickOrder_spec n a b _ _ (fun j => decide
      (orderFactor H S W p j * ((j:ℚ)+2) < 2^j)) hp
    (factorDepth_spec h (by omega : b ≤ n)) (fun _ hj => test_spec h hj)

def computeDigits (hn : 6 ≤ n) (H S W p m : ℕ) :=
  priced (digitExpr hn H S W p m) (partialK hn S (m+1)).2 2

def computeMesh (hn : 6 ≤ n) (K U : Formula n) (p H R T S W m : ℕ) :=
  priced (meshArg hn K U p H R T S W m) (partialK hn S (m+1)).2 3

structure Output where
  order : ℕ
  digits : ℕ
  meshDepth : ℕ
  cost : ℕ

def run (a : ℕ × ℕ) (f g : ℕ → ℕ × ℕ) :=
  let l := f a.1
  let e := g a.1
  Output.mk a.1 l.1 e.1 (a.2+l.2+e.2)

def Correct (x : Output) (m l d n : ℕ) :=
  x.order = m ∧ x.digits = l ∧ x.meshDepth = d ∧ x.cost ≤ (4*n+12)*slotCost n

theorem run_spec (a : ℕ × ℕ) (f g : ℕ → ℕ × ℕ) (m l d n : ℕ)
    (ha : Bound a m ((4*n+3)*slotCost n)) (hf : Bound (f m) l (4*slotCost n))
    (hg : Bound (g m) d (5*slotCost n)) :
    Correct (run a f g) m l d n := by
  dsimp only [Correct,run]
  rw [ha.1]
  exact ⟨rfl,hf.1,hg.1,(Nat.add_le_add (Nat.add_le_add ha.2 hf.2) hg.2).trans
    (by rw [← add_mul,← add_mul])⟩

def schedule (k σ : ℚ) (p H R T S W : ℕ) :=
  let h := @base_fit H S W p k σ R T
  let b := input_bounds k σ p H R T S W
  run (orderRun h.six H S W p) (computeDigits h.six H S W p)
    (computeMesh h.six (input k b.1) (input σ b.2.1) p H R T S W)

theorem schedule_spec (k σ : ℚ) (p H R T S W : ℕ) :
    let m := order H S W p
    Correct (schedule k σ p H R T S W) m (digits H S W p m)
      (meshDepth k σ p H R T S W m) (base k σ p H R T S W) := by
  intro m
  let h := @base_fit H S W p k σ R T
  have hm : m ≤ base k σ p H R T S W :=
    (Nat.le_succ _).trans ((index_bounds H S W p).1.trans (Nat.le_add_left _ _))
  have hr := (norm_bound (S:=S) h.six hm).2
  let b := input_bounds k σ p H R T S W
  have he := meshRun_spec h hm (input k b.1) (input σ b.2.1) rfl rfl b.2.2.1 b.2.2.2
  rw [input_value,input_value] at he
  exact run_spec _ _ _ m _ _ _ (order_specification h)
    (priced_spec (digitRun_spec h hm) hr 2) (priced_spec he hr 3)

theorem price_bound (n C p : ℕ) (hn : 0 < n) (h : n ≤ C*(p+1)) :
    (4*n+12)*slotCost n ≤ 2^158*C^28*(p+1)^28 := by
  calc
    _ ≤ 16*n*(2^154*n^27) := Nat.mul_le_mul (by omega) (slotCost_bound n hn)
    _ = 2^158*n^28 := by ring
    _ ≤ 2^158*(C*(p+1))^28 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [mul_pow C, mul_assoc]

theorem schedule_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ A : ℕ, ∀ p, let z := params k σ p; (schedule k σ p z.H z.R z.T z.S z.W).cost ≤ A*(p+1)^28 := by
  obtain ⟨C,hC⟩ := argSize_bound k σ hk hs
  refine ⟨2^158*C^28,fun p => ?_⟩
  intro z
  have hn : 0 < argSize k σ p :=
    lt_of_lt_of_le (by decide : 0 < 128) (@base_fit z.H z.S z.W p k σ z.R z.T).big
  exact (schedule_spec k σ p z.H z.R z.T z.S z.W).2.2.2.trans
    (price_bound _ C p hn (hC p))

end Witsenhausen.Numeric.MeshCost

