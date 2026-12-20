module

public import Witsenhausen.TableTraffic

@[expose] public section

/-!
# Bounded word evaluation of the rational mesh schedule

The Taylor-order search, rectangle digit count and mesh-depth tests use
the same rational norm estimates. Each norm expansion computes the
integer square roots in its coefficients with the digit algorithm.
-/
namespace Witsenhausen.Numeric.MeshCost
open Bits Bits.Formula CellCost EffortCost

variable {n : ℕ}

def depthRun (e : Formula n) :=
  let w := operandBits n
  let a := visit w e
  let b := MassCost.down w a.1
  let c := SetupCost.lengthScan w w b.1
  (c.1,a.2+b.2+c.2)

theorem size_depth (x : ℚ) : ⌊max 0 x⌋₊.size = depth x := by
  have h (d : ℕ) : ⌊max 0 x⌋₊.size ≤ d ↔ depth x ≤ d := by
    rw [Nat.size_le,depth_spec,Nat.floor_lt (le_max_left _ _),max_lt_iff,
      Nat.cast_pow,Nat.cast_ofNat,and_iff_right (by positivity)]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem depthRun_spec (hn : 6 ≤ n) (e : Formula n) (hs : e.size ≤ formulaSlots n) :
    (depthRun e).1 = depth e.eval.value ∧ (depthRun e).2 ≤ 2*slotCost n := by
  obtain ⟨hf,hc⟩ := slot_fits n e hs
  obtain ⟨ha,hb,hd⟩ := MassCost.down_spec hf (SetupCost.width_pos hn) le_rfl
  obtain ⟨he,hg⟩ := SetupCost.lengthScan_spec (operandBits n) _ _ hb
  simp only [depthRun,visit_eq]
  rw [he,hg,hd,ha,size_depth]
  have h := SetupCost.basic hn
  exact ⟨rfl,by omega⟩

def smaller (e f : Formula n) :=
  let w := operandBits n
  let x := visit w e
  let y := visit w f
  (!(y.1.le x.1),x.2+y.2+primitiveCost w)

theorem smaller_spec (hn : 6 ≤ n) (e f : Formula n)
    (he : e.size ≤ formulaSlots n) (hf : f.size ≤ formulaSlots n) :
    (smaller e f).1 = decide (e.eval.value < f.eval.value) ∧
    (smaller e f).2 ≤ 3*slotCost n := by
  simp only [smaller,visit_eq]
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',← Bool.not_eq_true,Word.le_spec,not_le,decide_eq_true_eq]
  · have hs := SetupCost.basic hn
    have ha := (slot_fits n e he).2
    have hb := (slot_fits n f hf).2
    omega

def termK (hn : 6 ≤ n) (S j : ℕ) : Formula n × ℕ :=
  let w := NoiseCost.weight hn j
  (node .times (node .times (power hn (node .plus (lit hn j) (lit hn 1)) 2) w.1)
    (power hn (lit hn S) j),w.2)

def partialK (hn : 6 ≤ n) (S m : ℕ) :=
  NoiseCost.accumulate hn (termK hn S) m

def normK (hn : 6 ≤ n) (S m : ℕ) :=
  let tail := node .quotient (node .plus
      (power hn (node .plus (lit hn m) (lit hn 3)) 2) (lit hn 2))
    (power hn (lit hn 2) m)
  node .plus (node .plus (lit hn 1) (partialK hn S (m+1)).1) tail

theorem norm_value (hn : 6 ≤ n) {S m : ℕ} (hS : S ≤ n) (hm : m ≤ n) :
    (normK hn S m).eval.value = normBound S m := by
  have he : (partialK hn S (m+1)).1.eval.value =
      ∑ j ∈ Finset.range (m+1), ((j:ℚ)+1)^2 * weight j * (S:ℚ)^j := by
    rw [partialK, NoiseCost.accumulate_value]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hm
    simp only [termK,eval,Op.run,Word.mul_value,power_value,Word.add_value,
      NoiseCost.weight_value hn j h,lit_value hn j (by omega),lit_value hn 1 (by omega),
      lit_value hn S (by omega),Nat.cast_one]
    rfl
  simp only [normK,eval,Op.run,Word.add_value,Word.div_value,power_value,
    lit_value hn 1 (by omega),lit_value hn 2 (by omega),lit_value hn 3 (by omega),
    lit_value hn m (by omega),he,normBound,tailK]
  norm_num

theorem partial_bound (hn : 6 ≤ n) (S j : ℕ) (hj : j ≤ n+1) :
    (partialK hn S j).1.size ≤ 1+j*(6*n+14) ∧
    (partialK hn S j).2 ≤ j*primitiveCost (operandBits n) := by
  unfold partialK
  induction j with
  | zero => simp [NoiseCost.accumulate,lit_size]
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    constructor
    · simp only [NoiseCost.accumulate,termK,NoiseCost.weight,size,power_size,lit_size]
      rw [Nat.succ_mul j (6*n+14)]
      omega
    · simp only [NoiseCost.accumulate,termK,NoiseCost.weight,MassCost.digits_eq]
      rw [Nat.succ_mul j (primitiveCost (operandBits n))]
      exact Nat.add_le_add hb (NoiseCost.root_le n)

theorem norm_bound (hn : 6 ≤ n) {S m : ℕ} (hm : m ≤ n) :
    (normK hn S m).size ≤ 48*(n+1)^2 ∧
    (partialK hn S (m+1)).2 ≤ slotCost n := by
  obtain ⟨ha,hb⟩ := partial_bound hn S (m+1) (by omega)
  have h₁ := Nat.mul_le_mul_right (6*n+14) (Nat.succ_le_succ hm)
  constructor
  · simp only [normK,size,lit_size,power_size]
    linarith only [ha,h₁,hm,Nat.zero_le n,Nat.zero_le (n^2)]
  · have h : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide) _
    have hs := SetupCost.reserve hn
    exact hb.trans (Nat.mul_le_mul_right _ (show m+1 ≤ formulaSlots n by omega))

structure Fits (n H S W p : ℕ) : Prop where
  big : 128 ≤ n
  hH : H ≤ n
  hS : S ≤ n
  hW : W ≤ n
  hp : p ≤ n
  exponent : 2*H*(1+S) ≤ n
  cap : orderCap H S W p ≤ n

theorem Fits.six {H S W p : ℕ} (h : Fits n H S W p) : 6 ≤ n := by
  have := h.big
  omega

def tol (hn : 6 ≤ n) (p : ℕ) :=
  node .quotient (lit hn 1) (node .times (lit hn 32) (power hn (lit hn 2) p))

def floorB (hn : 6 ≤ n) (H S : ℕ) :=
  node .quotient (lit hn 1) (power hn (lit hn 2) (2*H*(1+S)))

def factor (hn : 6 ≤ n) (H S W p m : ℕ) :=
  let b := floorB hn H S
  let amp := node .plus (node .quotient (lit hn 1) b)
    (node .quotient (normK hn S m) (power hn b 2))
  node .quotient (node .times (node .times (lit hn 8) (lit hn W)) amp) (tol hn p)

variable {H S W p m : ℕ}

theorem tol_value (hn : 6 ≤ n) (h : 128 ≤ n) (p : ℕ) :
    (tol hn p).eval.value = tolerance p := by
  simp only [tol,eval,Op.run,Word.mul_value,Word.div_value,power_value,
    lit_value hn 1 (by omega),lit_value hn 2 (by omega),lit_value hn 32 (by omega),tolerance]
  norm_num

theorem floor_value (hn : 6 ≤ n) (H S : ℕ) :
    (floorB hn H S).eval.value = b0 H S := by
  simp only [floorB,eval,Op.run,Word.div_value,power_value,
    lit_value hn 1 (by omega),lit_value hn 2 (by omega),b0]
  norm_num

theorem factor_spec (h : Fits n H S W p) (hm : m ≤ n) :
    (factor h.six H S W p m).eval.value = orderFactor H S W p m ∧
    (factor h.six H S W p m).size ≤ 128*(n+1)^2 := by
  have hw := h.hW
  have hp := h.hp
  have he := h.exponent
  have hn := h.big
  constructor
  · simp only [factor,eval,Op.run,Word.mul_value,Word.add_value,Word.div_value,
      floor_value,norm_value h.six h.hS hm,tol_value h.six hn,power_value,
      lit_value h.six 8 (by omega),lit_value h.six W (by omega),lit_value h.six 1 (by omega),
      orderFactor,amplification,Nat.cast_one,Nat.cast_ofNat]
  · simp only [factor,floorB,tol,size,power_size,lit_size]
    linarith only [(norm_bound (S:=S) h.six hm).1,hp,he,hn,Nat.zero_le (n^2)]


def base (k σ : ℚ) (p H R T S W : ℕ) :=
  128 + inputSize k σ + p + H + R + T + S + W + 2*H*(1+S) + indexBudget H S W p

def argSize (k σ : ℚ) (p : ℕ) :=
  let z := params k σ p
  base k σ p z.H z.R z.T z.S z.W

theorem base_fit (k σ : ℚ) (R T : ℕ) : Fits (base k σ p H R T S W) H S W p := by
  have := order_cap_growth H S W p
  constructor <;> unfold base <;> omega

theorem input_bounds (k σ : ℚ) (p H R T S W : ℕ) :
    let n := base k σ p H R T S W
    k.num.natAbs + k.den ≤ n ∧ σ.num.natAbs + σ.den ≤ n ∧ R ≤ n ∧ T ≤ n := by
  unfold base inputSize
  dsimp only
  omega

theorem argSize_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p, argSize k σ p ≤ C*(p+1) := by
  obtain ⟨D,hD⟩ := core_linear k σ hk hs
  let B := ceilQ (2+2*σ)
  let H := ceilQ (2+2*σ+2*σ^2)
  let G := growthConstant k σ B H
  refine ⟨128+D+2*G,fun p => ?_⟩
  let z := params k σ p
  have h : indexBudget z.H z.S z.W p ≤ G*(p+1) := budget_growth k σ hk hs B H p
  have hh : 2*z.H*(1+z.S) ≤ indexBudget z.H z.S z.W p := by
    unfold indexBudget factorExponent ampExponent
    omega
  have hc : inputSize k σ + p + z.H + z.R + z.T + z.S + z.W ≤ D*(p+1) :=
    le_trans (by unfold coreSize z; dsimp only; omega) (hD p)
  change base k σ p z.H z.R z.T z.S z.W ≤ _
  unfold base
  linarith only [h,hh,hc,Nat.zero_le p]

end Witsenhausen.Numeric.MeshCost
