module

public import Witsenhausen.MeshSchedule

@[expose] public section

namespace Witsenhausen.Numeric.RadiusCost
open Bits Bits.Formula CellCost EffortCost MeshCost
variable {n B p j t : ℕ}
set_option maxRecDepth 230

def risk (hn : 6 ≤ n) (B : ℕ) :=
  node .plus (lit hn 8) (node .times (lit hn 2) (power hn (lit hn B) 2))

theorem risk_value (hn : 6 ≤ n) (hb : B ≤ n) :
    (risk hn B).eval.value = (riskBound B : ℚ) := by
  simp only [risk,eval,Op.run,Word.add_value,Word.mul_value,power_value,
    lit_value hn 8 (by omega),lit_value hn 2 (by omega),lit_value hn B (by omega),
    riskBound,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def checkCut (hn : 6 ≤ n) (K U : Formula n) (B j t : ℕ) :=
  let a := node .plus (node .times (node .times (lit hn 2) U) (lit hn (2*j))) (lit hn 1)
  let b := lit hn t
  let x := smaller a b
  let y := smaller (node .quotient (risk hn B) K) (power hn (node .minus b a) 2)
  (x.1 && y.1,x.2+y.2)

theorem checkCut_spec (hn : 6 ≤ n) (K U : Formula n) (hK : K.size = 1) (hU : U.size = 1)
    (hk : 0 < K.eval.value) (hs : 0 < U.eval.value)
    (hb : B ≤ n) (hj : j ≤ n) (ht : t ≤ n) :
    (checkCut hn K U B j t).1 = decide (actionCutoff K.eval.value U.eval.value B (2*j) ≤ t) ∧
    (checkCut hn K U B j t).2 ≤ 6*slotCost n := by
  let a := node .plus (node .times (node .times (lit hn 2) U) (lit hn (2*j))) (lit hn 1)
  let b := lit hn t
  have h := SetupCost.reserve hn
  have hl : 100 ≤ formulaSlots n := by
    have : 0 < (n+1)^2 := by positivity
    omega
  obtain ⟨hx,hxc⟩ := smaller_spec hn a b
    (by simp only [a,size,lit_size,hU]; omega) (by rw [lit_size]; omega)
  obtain ⟨hy,hyc⟩ := smaller_spec hn (node .quotient (risk hn B) K)
    (power hn (node .minus b a) 2)
    (by simp only [risk,size,power_size,lit_size,hK]; omega)
    (by simp only [a,b,size,power_size,lit_size,hU]; omega)
  constructor
  · dsimp only [checkCut]
    rw [hx,hy]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,cutoff_le _ _ hk hs,a,b,eval,Op.run,
      Word.add_value,Word.mul_value,Word.sub_value,Word.div_value,power_value,risk_value hn hb,
      lit_value hn 2 (by omega),lit_value hn 1 (by omega),lit_value hn (2*j) (by omega),
      lit_value hn t (by omega),Nat.cast_ofNat,Nat.cast_one]
  · exact (Nat.add_le_add hxc hyc).trans (by rw [← add_mul])

def cut (hn : 6 ≤ n) (K U : Formula n) (B j : ℕ) :=
  search (checkCut hn K U B j) 0 n

theorem first_least (a n : ℕ) (ha : a ≤ n) :
    first (fun i => decide (a ≤ i)) 0 n = a := by
  obtain ⟨_,_,he,hf⟩ := first_spec (fun i => decide (a ≤ i)) 0 n
  apply le_antisymm
  · by_contra! h
    simpa using hf a (Nat.zero_le _) h
  · exact of_decide_eq_true (he (decide_eq_true (by omega)))

theorem cut_spec (hn : 6 ≤ n) (K U : Formula n) (hK : K.size = 1) (hU : U.size = 1)
    (hk : 0 < K.eval.value) (hs : 0 < U.eval.value)
    (hb : B ≤ n) (hj : j ≤ n) (ht : actionCutoff K.eval.value U.eval.value B (2*j) ≤ n) :
    Bound (cut hn K U B j) (actionCutoff K.eval.value U.eval.value B (2*j)) (n*(6*slotCost n)) := by
  obtain ⟨he,hc⟩ := search_spec (checkCut hn K U B j)
    (fun i => decide (actionCutoff K.eval.value U.eval.value B (2*j) ≤ i)) 0 n
    (6*slotCost n) (fun i _ hi => checkCut_spec hn K U hK hU hk hs hb hj (by omega : i ≤ n))
  exact ⟨he.trans (first_least _ n ht),hc⟩

end Witsenhausen.Numeric.RadiusCost
