module

public import Witsenhausen.RadiusSearch

@[expose] public section

namespace Witsenhausen.Numeric.GridCost
open Bits Bits.Formula CellCost EffortCost MeshCost
variable {n p R T W e : ℕ} {K U : Formula n}
set_option maxRecDepth 240

def start (hn : 6 ≤ n) (U : Formula n) :=
  let b := node .plus (lit hn 2) (node .times (lit hn 2) U)
  let h := node .plus b (node .times (lit hn 2) (power hn U 2))
  (SetupCost.up b,SetupCost.up h)

theorem ceil_eq (q : ℚ) : ⌈q⌉₊ = ceilQ q := by
  have h (m : ℕ) : ceilQ q ≤ m ↔ q ≤ m := by
    rw [ceilQ,Int.toNat_le,Rat.ceil_le_iff,Int.cast_natCast]
  exact le_antisymm (Nat.ceil_le.mpr ((h _).mp le_rfl)) ((h _).mpr (Nat.le_ceil _))

theorem start_spec (hn : 6 ≤ n) (hU : U.size = 1) (hs : 0 < U.eval.value) :
    MeshCost.Bound (start hn U).1 (ceilQ (2+2*U.eval.value)) (2*slotCost n) ∧
    MeshCost.Bound (start hn U).2 (ceilQ (2+2*U.eval.value+2*U.eval.value^2)) (2*slotCost n) := by
  let b := node .plus (lit hn 2) (node .times (lit hn 2) U)
  let z := node .plus b (node .times (lit hn 2) (power hn U 2))
  have hb : b.eval.value = 2+2*U.eval.value := by
    simp only [b,eval,Op.run,Word.add_value,Word.mul_value,lit_value hn 2 (by omega),Nat.cast_ofNat]
  have hz : z.eval.value = 2+2*U.eval.value+2*U.eval.value^2 := by
    simp only [z,eval,Op.run,Word.add_value,Word.mul_value,lit_value hn 2 (by omega),
      Nat.cast_ofNat,power_value,hb]
  have hm : 40 ≤ formulaSlots n := by
    have := SetupCost.reserve hn
    have : 0 < (n+1)^2 := by positivity
    omega
  have h₁ := SetupCost.up_spec hn b (by simp only [b,size,lit_size,hU]; omega)
    (by rw [hb]; positivity)
  have h₂ := SetupCost.up_spec hn z (by simp only [z,b,size,power_size,lit_size,hU]; omega)
    (by rw [hz]; positivity)
  rw [hb,ceil_eq] at h₁
  rw [hz,ceil_eq] at h₂
  exact ⟨h₁,h₂⟩

def cells (hn : 6 ≤ n) (R e : ℕ) :=
  node .times (node .times (lit hn 2) (lit hn R)) (power hn (lit hn 2) e)

theorem cell_value (hn : 6 ≤ n) (hr : R ≤ n) (e : ℕ) :
    (cells hn R e).eval.value = ((2*R*2^e : ℕ) : ℚ) := by
  simp only [cells,eval,Op.run,Word.mul_value,power_value,lit_value hn 2 (by omega),
    lit_value hn R (by omega),Nat.cast_mul,Nat.cast_pow]

theorem cell_spec (hn : 6 ≤ n) (hr : R ≤ n) (he : e ≤ n) :
    MeshCost.Bound (SetupCost.up (cells hn R e)) (2*R*2^e) (2*slotCost n) := by
  have h := SetupCost.up_spec hn (cells hn R e)
    (by simp only [cells,size,lit_size,power_size]
        linarith only [SetupCost.reserve hn,he,hn,Nat.zero_le (n^2)])
    (by rw [cell_value hn hr]; positivity)
  rwa [cell_value hn hr,Nat.ceil_natCast] at h

def lastArg (hn : 6 ≤ n) (K U : Formula n) (p R T W e : ℕ) :=
  let a := node .plus (lit hn T) (node .times U (lit hn R))
  let b := node .plus (node .times K (power hn a 2)) (power hn (lit hn W) 2)
  node .quotient (node .times (node .times (lit hn 128) (cells hn R e))
    (node .plus b (lit hn 1))) (tol hn p)

def target (k σ : ℚ) (p R T W e : ℕ) :=
  depth (128*((2*R*2^e : ℕ):ℚ)*(k*(T+σ*R)^2+(W:ℚ)^2+1)/tolerance p)

theorem last_spec (hn : 6 ≤ n) (h : 128 ≤ n) (hK : K.size = 1) (hU : U.size = 1)
    (hp : p ≤ n) (hr : R ≤ n) (ht : T ≤ n) (hw : W ≤ n) (he : e ≤ n) :
    Measured (lastArg hn K U p R T W e) (target K.eval.value U.eval.value p R T W e) := by
  refine measured hn ?_ ?_
  · simp only [lastArg,cells,tol,size,power_size,lit_size,hK,hU]
    linarith only [SetupCost.reserve hn,hp,he,hn,Nat.zero_le (n^2)]
  · simp only [target,lastArg,eval,Op.run,Word.add_value,Word.mul_value,Word.div_value,
      power_value,cell_value hn hr,tol_value hn h,lit_value hn T (by omega),
      lit_value hn R (by omega),lit_value hn W (by omega),lit_value hn 128 (by omega),
      lit_value hn 1 (by omega),Nat.cast_ofNat,Nat.cast_one]

def init (σ : ℚ) :=
  let n := 6+σ.num.natAbs+σ.den
  start (n:=n) (by unfold n; omega) (input σ (by unfold n; omega))

theorem init_spec (σ : ℚ) (hs : 0 < σ) :
    let n := 6+σ.num.natAbs+σ.den
    MeshCost.Bound (init σ).1 (ceilQ (2+2*σ)) (2*slotCost n) ∧
    MeshCost.Bound (init σ).2 (ceilQ (2+2*σ+2*σ^2)) (2*slotCost n) := by
  intro n
  let U := input (n:=n) σ (by unfold n; omega)
  have h := start_spec (U:=U) (by unfold n; omega) rfl (by unfold U; rwa [input_value])
  unfold U at h
  rwa [input_value] at h

def width (k σ : ℚ) (p R T W e : ℕ) :=
  128+inputSize k σ+p+R+T+W+e

theorem bounds (k σ : ℚ) (p R T W e : ℕ) :
    let n := width k σ p R T W e
    k.num.natAbs + k.den ≤ n ∧ σ.num.natAbs + σ.den ≤ n ∧ 128 ≤ n ∧
    p ≤ n ∧ R ≤ n ∧ T ≤ n ∧ W ≤ n ∧ e ≤ n := by
  unfold width inputSize
  dsimp only
  omega

structure Grid where
  nu : ℕ
  nt : ℕ
  d : ℕ
  price : ℕ

def finish (k σ : ℚ) (p R T W e : ℕ) :=
  let h := bounds k σ p R T W e
  let hn := le_trans (by decide : 6 ≤ 128) h.2.2.1
  let a := SetupCost.up (cells hn R e)
  let b := SetupCost.up (cells hn T e)
  let c := depthRun (lastArg hn (input k h.1) (input σ h.2.1) p R T W e)
  Grid.mk a.1 b.1 c.1 (a.2+b.2+c.2)

theorem finish_spec (k σ : ℚ) (p R T W e : ℕ) :
    let z := finish k σ p R T W e
    z.nu = 2*R*2^e ∧ z.nt = 2*T*2^e ∧ z.d = target k σ p R T W e ∧
    z.price ≤ 6*slotCost (width k σ p R T W e) := by
  let h := bounds k σ p R T W e
  obtain ⟨hk,hs,hn,hp,hr,ht,hw,he⟩ := h
  have h6 := le_trans (by decide : 6 ≤ 128) hn
  have ha := cell_spec h6 hr he
  have hb := cell_spec h6 ht he
  have hc := last_spec (K:=input k hk) (U:=input σ hs) h6 hn rfl rfl hp hr ht hw he
  rw [input_value,input_value] at hc
  exact ⟨ha.1,hb.1,hc.1,(Nat.add_le_add (Nat.add_le_add ha.2 hb.2) hc.2).trans
    (by rw [← add_mul,← add_mul])⟩

def scale (k σ : ℚ) (p : ℕ) :=
  let z := params k σ p
  meshDepth k σ p z.H z.R z.T z.S z.W z.m

theorem scale_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ E : ℕ, ∀ p, scale k σ p ≤ E*(p+1) := by
  obtain ⟨E,hE⟩ := mesh_growth k σ hk hs
  refine ⟨E,fun p => ?_⟩
  have hr : 2 ≤ (params k σ p).R := (radius_spec k σ hk hs (ceilQ (2+2*σ)) p).1
  have h : 2^scale k σ p ≤ (params k σ p).nu :=
    Nat.le_mul_of_pos_left _ (show 0 < 2*(params k σ p).R by omega)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans (hE p).1)

theorem finish_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p, let z := params k σ p; (finish k σ p z.R z.T z.W (scale k σ p)).price ≤ C*(p+1)^27 := by
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  obtain ⟨D,hD⟩ := core_linear k σ hk hs
  let C := 128+D+E
  refine ⟨6*2^154*C^27,fun p => ?_⟩
  intro z
  let n := width k σ p z.R z.T z.W (scale k σ p)
  have hl : 0 < n := by unfold n width; omega
  have hd : inputSize k σ + p + z.R + z.T + z.W ≤ D*(p+1) :=
    le_trans (by unfold coreSize z; dsimp only; omega) (hD p)
  have hu : n ≤ C*(p+1) := by
    unfold n width C
    rw [add_mul,add_mul,mul_add 128]
    have := hE p
    omega
  refine (finish_spec k σ p z.R z.T z.W (scale k σ p)).2.2.2.trans ?_
  calc
    _ ≤ 6*(2^154*n^27) := Nat.mul_le_mul_left _ (slotCost_bound n hl)
    _ ≤ 6*(2^154*(C*(p+1))^27) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    _ = _ := by rw [mul_pow C]; simp only [mul_assoc]

end Witsenhausen.Numeric.GridCost
