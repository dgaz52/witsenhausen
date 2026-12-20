module

public import Witsenhausen.GridCost

@[expose] public section

/-!
# Arithmetic cost of constructing a solver stage

For a fixed rational instance the array widths use fixed padding constants
as in the component bounds. The five additions that construct S and W are
charged at a common width. Control flow, computing padding and allocating
scratch storage remain outside this arithmetic model.
-/
namespace Witsenhausen.Numeric.StageCost
open Bits
set_option maxRecDepth 220

def width (B R T : ℕ) := 6*(1+B+R+T)

theorem add_fit (B R T : ℕ) :
    let n := width B R T
    1 < 2^n ∧ B < 2^n ∧ R < 2^n ∧ T < 2^n ∧ T+R < 2^n ∧
    T+(T+R) < 2^n ∧ T+(T+R)+(T+R) < 2^n ∧
    T+(T+R)+(T+R)+B < 2^n ∧ T+(T+R)+(T+R)+B+1 < 2^n := by
  intro n
  have h := Nat.lt_two_pow_self (n:=n)
  unfold n width at *
  omega

def produce (k σ : ℚ) (p : ℕ) : Params × ℕ :=
  let a := GridCost.init σ
  let B := a.1.1
  let H := a.2.1
  let b := RadiusCost.run k σ B p
  let R := b.R
  let T := b.T
  let S := T+R
  let W := T+S+S+B+1
  let c := MeshCost.schedule k σ p H R T S W
  let g := GridCost.finish k σ p R T W c.meshDepth
  (⟨B,H,R,T,S,W,c.order,c.digits,g.nu,g.nt,g.d⟩,
   a.1.2+a.2.2+b.price+5*scanCost (width B R T)+c.cost+g.price)

def price (k σ : ℚ) (p : ℕ) :=
  let a := GridCost.init σ
  let z := params k σ p
  a.1.2+a.2.2+(RadiusCost.run k σ z.B p).price+5*scanCost (width z.B z.R z.T)+
    (MeshCost.schedule k σ p z.H z.R z.T z.S z.W).cost+
    (GridCost.finish k σ p z.R z.T z.W (GridCost.scale k σ p)).price

theorem produce_spec (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    produce k σ p = (params k σ p,price k σ p) := by
  let z := params k σ p
  have hb : (GridCost.init σ).1.1 = z.B := (GridCost.init_spec σ hs).1.1
  have hh : (GridCost.init σ).2.1 = z.H := (GridCost.init_spec σ hs).2.1
  have hr : (RadiusCost.run k σ z.B p).R = z.R := (RadiusCost.run_spec k σ hk hs z.B p).1
  have ht : (RadiusCost.run k σ z.B p).T = z.T := (RadiusCost.run_spec k σ hk hs z.B p).2.1
  have hw : z.T+(z.T+z.R)+(z.T+z.R)+z.B+1 = z.W := by
    change _ = 3*z.T+2*z.R+z.B+1
    omega
  let c := MeshCost.schedule k σ p z.H z.R z.T z.S z.W
  have h := MeshCost.schedule_spec k σ p z.H z.R z.T z.S z.W
  have hm : c.order = z.m := h.1
  have hl : c.digits = z.l := h.2.1
  have he : c.meshDepth = GridCost.scale k σ p := h.2.2.1
  let g := GridCost.finish k σ p z.R z.T z.W (GridCost.scale k σ p)
  have hf := GridCost.finish_spec k σ p z.R z.T z.W (GridCost.scale k σ p)
  have hu : g.nu = z.nu := hf.1
  have hv : g.nt = z.nt := hf.2.1
  have hd : g.d = z.d := hf.2.2.1
  dsimp only [produce]
  rw [hb,hh,hr,ht,hw,show z.T+z.R = z.S from rfl]
  unfold c at hm hl he
  unfold g at hu hv hd
  rw [hm,hl,he,hu,hv,hd]
  rfl

theorem add_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ A : ℕ, ∀ p, let z := params k σ p; 5*scanCost (width z.B z.R z.T) ≤ A*(p+1) := by
  obtain ⟨D,hD⟩ := core_linear k σ hk hs
  refine ⟨240*D,fun p => ?_⟩
  intro z
  have h : 1+z.B+z.R+z.T ≤ D*(p+1) :=
    le_trans (by unfold coreSize z; dsimp only; omega) (hD p)
  rw [scanCost,repeatCost_eq,width,mul_assoc 240]
  omega

theorem price_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p, price k σ p ≤ C*(p+1)^58 := by
  let a := GridCost.init σ
  let I := a.1.2+a.2.2
  obtain ⟨R,hR⟩ := RadiusCost.run_bound k σ hk hs (ceilQ (2+2*σ))
  obtain ⟨A,hA⟩ := add_bound k σ hk hs
  obtain ⟨M,hM⟩ := MeshCost.schedule_bound k σ hk hs
  obtain ⟨G,hG⟩ := GridCost.finish_bound k σ hk hs
  refine ⟨I+R+A+M+G,fun p => ?_⟩
  rw [add_mul,add_mul,add_mul,add_mul]
  have hh (n : ℕ) (hn : n ≤ 58) : (p+1)^n ≤ (p+1)^58 := Nat.pow_le_pow_right (by omega) hn
  have hi : I ≤ I*(p+1)^58 := Nat.le_mul_of_pos_right _ (by positivity)
  have ha : p+1 ≤ (p+1)^58 := Nat.le_self_pow (by decide) _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi (hR p))
    ((hA p).trans (Nat.mul_le_mul_left _ ha)))
    ((hM p).trans (Nat.mul_le_mul_left _ (hh 28 (by decide)))))
    ((hG p).trans (Nat.mul_le_mul_left _ (hh 27 (by decide))))

def total (k σ : ℚ) (p : ℕ) := ∑ q ∈ Finset.range (p+1), (produce k σ q).2

theorem total_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ C : ℕ, ∀ p, total k σ p ≤ C*(p+1)^59 := by
  obtain ⟨C,hC⟩ := price_bound k σ hk hs
  refine ⟨C,fun p => ?_⟩
  calc
    _ ≤ ∑ _q ∈ Finset.range (p+1), C*(p+1)^58 := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [produce_spec k σ hk hs q]
      exact (hC q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Finset.mem_range.mp hq) _))
    _ = (p+1)*(C*(p+1)^58) := by simp
    _ = _ := by rw [mul_comm (p+1),mul_assoc,← pow_succ]

def generated (k σ : ℚ) (q : ℕ) := (produce k σ q).1

theorem generated_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    generated k σ = params k σ := by
  funext q
  rw [generated,produce_spec k σ hk hs]

open ScoreExecution TableStorage TableTraffic

/-- Feed generated parameters to prefix setup, extraction and degree
generation. Repeated references to the same stage denote cached data.
The table routines retain their extensional parameter specification. -/
def executeWith (k σ : ℚ) (p : ℕ) (F : ℕ → Params) (h : F = params k σ) :=
  let a := fun q => (⟨_,_,_,_, adaptiveData (F q) k σ⟩ : RationalTables.Stage)
  let u := PrefixCost.setup a p
  let s := route k σ p
  let i := if s.1 < 2^u.2.1 then s.1 else 0
  let r := PrefixCost.extract a p p i
  let b := output k σ p (cast (congrArg (fun G : ℕ → Params => RectIdx (G p).m (G p).l) h) r.1)
  let deg := ∑ q ∈ Finset.range (p+1), (SetupCost.setup (F q)).2
  let arithmetic := (evaluate k σ p).2 + scorePrice (F p) (ScoreExecution.width (scale k σ p))
  (b,s.2+arithmetic+deg+u.2.2+PrefixCost.fee u.1+stagePrice k σ p)

def execute (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :=
  let a := executeWith k σ p (generated k σ) (generated_eq k σ hk hs)
  (a.1,a.2+total k σ p)

theorem execute_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    execute k σ hk hs p = ((TableTraffic.execute k σ p).1,
      (TableTraffic.execute k σ p).2+total k σ p) := by
  unfold execute
  generalize_proofs h
  revert h
  rw [generated_eq k σ hk hs]
  intro h
  rfl

theorem solver_with_stages (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, SearchExecution.decode (execute k σ hk hs p).1 = solve k σ p ∧
      (execute k σ hk hs p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨A,hA⟩ := solver_with_traffic k σ hk hs
  obtain ⟨B,hB⟩ := total_bound k σ hk hs
  let C := A+B+59
  refine ⟨C+1,fun p => ?_⟩
  rw [execute_eq k σ hk hs p]
  refine ⟨(hA p).1,?_⟩
  have hp : p+1 ≤ (p+1)^2 := Nat.le_self_pow (by decide) _
  have ha := (hA p).2.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (show A ≤ C by unfold C; omega)))
  have hb : total k σ p ≤ 2^(C*(p+1)^2) := by
    calc
      _ ≤ B*(p+1)^59 := hB p
      _ ≤ 2^B*(2^(p+1))^59 :=
        Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
      _ = 2^(B+(p+1)*59) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have : B ≤ B*(p+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
        unfold C
        rw [add_mul (A+B) 59,add_mul A B]
        omega
  calc
    _ ≤ 2^(C*(p+1)^2)+2^(C*(p+1)^2) := Nat.add_le_add ha hb
    _ = 2^(C*(p+1)^2+1) := by rw [pow_succ 2 (C*(p+1)^2),mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [add_mul C 1,one_mul]; omega)

end Witsenhausen.Numeric.StageCost
