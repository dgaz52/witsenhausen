module

public import Witsenhausen.StageCost

@[expose] public section

/-! Fixed-width binary output. Policy rows use signed numerator and
denominator words. The interpretation is a rational quotient, so neither
greatest-common-divisor normalization nor text formatting is required.
The packet layout is determined by the stage. -/
namespace Witsenhausen.Numeric.OutputWords
open Bits Bits.Formula CellCost SearchExecution
set_option maxRecDepth 230

structure Signed (w : ℕ) where
  negative : Bool
  magnitude : BitVec w

def put (w : ℕ) (x : ℤ) : Signed w :=
  ⟨decide (x < 0),BitVec.ofNat w x.natAbs⟩

def get {w : ℕ} (x : Signed w) : ℤ :=
  if x.negative then -(x.magnitude.toNat : ℤ) else x.magnitude.toNat

theorem get_put {w : ℕ} {x : ℤ} (h : x.natAbs < 2^w) : get (put w x) = x := by
  simp only [get,put,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,decide_eq_true_eq]
  split <;> omega

structure Fraction (w : ℕ) where
  top : Signed w
  bottom : Signed w

def store (w : ℕ) (x : Word) : Fraction w := ⟨put w x.num,put w x.den⟩

def rational {w : ℕ} (x : Fraction w) : ℚ := (get x.top : ℚ) / get x.bottom

theorem store_eq {w : ℕ} {x : Word} (h : x.fits w) : rational (store w x) = x.value := by
  simp only [rational,store,get_put h.1,get_put h.2,Word.value]

structure Packet (m l rows w : ℕ) where
  tag : BitVec w
  divisor : BitVec w
  B : BitVec w
  H : BitVec w
  R : BitVec w
  rectangle : Vector (BitVec l) (m+1)
  policy : Vector (Fraction w) rows

def interpret {m l rows w : ℕ} (x : Packet m l rows w) : Answer :=
  ⟨(x.tag.toNat:ℚ)/x.divisor.toNat,x.B.toNat,x.H.toNat,x.R.toNat,m,l,
   fun j => x.rectangle[j.val].toFin,List.ofFn fun i : Fin rows => rational x.policy[i.val]⟩

variable {n T N : ℕ} {z : Params}

def row (hn : 6 ≤ n) (T : ℕ) (i : Fin N) :=
  let u := EffortCost.visit (operandBits n) (center hn T N i.val)
  (store (operandBits n) u.1,u.2)

theorem row_spec (hn : 6 ≤ n) (ht : T ≤ n) (hN : N ≤ n) (i : Fin N) :
    rational (row hn T i).1 = mid T i ∧ (row hn T i).2 ≤ slotCost n := by
  have hs : (center hn T N i.val).size ≤ formulaSlots n := by
    simp only [center,size,lit_size]
    have := SetupCost.reserve hn
    have : 0 < (n+1)^2 := by positivity
    omega
  obtain ⟨hf,hc⟩ := slot_fits _ _ hs
  simp only [row,EffortCost.visit_eq,store_eq hf]
  refine ⟨?_,hc⟩
  simp only [center, eval, Op.run, Word.add_value, Word.sub_value, Word.div_value,
    Word.mul_value, lit_value hn 0 (by omega), lit_value hn 1 (by omega),
    lit_value hn 2 (by omega), lit_value hn T (by omega), lit_value hn N (by omega),
    lit_value hn i.val (by omega), mid]
  norm_num

def encode (hn : 6 ≤ n) (x : Encoded z) : Packet z.m z.l z.cells (operandBits n) :=
  let b := BitVec.ofNat (operandBits n)
  ⟨b x.tag,b (2^(3*z.d)),b z.B,b z.H,b z.R,
    Vector.ofFn fun j => BitVec.ofFin (x.rectangle j),
    Vector.ofFn fun i => (row hn z.T (x.indices i)).1⟩

structure Fits (x : Encoded z) (n : ℕ) : Prop where
  six : 6 ≤ n
  tag : x.tag < 2^(operandBits n)
  exp : 3*z.d < operandBits n
  b : z.B ≤ n
  h : z.H ≤ n
  r : z.R ≤ n
  t : z.T ≤ n
  act : z.actions ≤ n
  cells : z.cells ≤ n
  m : z.m ≤ n
  l : z.l ≤ n

theorem width_ge (hn : 6 ≤ n) : 20*(n+1) ≤ operandBits n := by
  have h := SetupCost.reserve hn
  have : 0 < (n+1)^2 := by positivity
  exact Nat.mul_le_mul_right _ (by omega)

theorem encode_eq {x : Encoded z} (h : Fits x n) : interpret (encode h.six x) = decode x := by
  have hw : n < 2^(operandBits n) := lt_of_le_of_lt
    (by have := width_ge h.six; omega) Nat.lt_two_pow_self
  have hd : 2^(3*z.d) < (2:ℕ)^(operandBits n) := Nat.pow_lt_pow_right (by decide) h.exp
  simp only [interpret,encode,Vector.getElem_ofFn,Fin.eta,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.tag,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt (h.b.trans_lt hw),
    Nat.mod_eq_of_lt (h.h.trans_lt hw),Nat.mod_eq_of_lt (h.r.trans_lt hw),
    (row_spec h.six h.t h.act _).1,Nat.cast_pow,Nat.cast_ofNat,decode]

def payloadBits (m l rows w : ℕ) := 5*w+(m+1)*l+rows*(2*(w+1))

/-- Three padded linear scans cover constructing the power-of-two
divisor, emitting the binary payload and reading it back. -/
def convert (hn : 6 ≤ n) (x : Encoded z) :=
  let a := ∑ i, (row hn z.T (x.indices i)).2
  (encode hn x,a+3*scanCost (payloadBits z.m z.l z.cells (operandBits n)))

theorem payload_bound {x : Encoded z} (h : Fits x n) :
    payloadBits z.m z.l z.cells (operandBits n) ≤ 2^24*n^5 := by
  have hn := h.six
  let w := operandBits n
  have hw : w+1 ≤ 2^20*n^4 := by
    have h' := Nat.mul_le_mul (slots_bound n (by omega)) (show n+1 ≤ 2*n by omega)
    have h1 : 1 ≤ n^4 := Nat.one_le_pow _ _ (by omega)
    unfold w operandBits
    linarith only [h',h1]
  have hL : z.l ≤ w+1 := by have := width_ge hn; have := h.l; unfold w; omega
  have a : 5*w ≤ 5*n*(w+1) := Nat.mul_le_mul (by omega) (by omega)
  have b : (z.m+1)*z.l ≤ 2*n*(w+1) :=
    Nat.mul_le_mul (by have := h.m; omega) hL
  have c := Nat.mul_le_mul_right (2*(w+1)) h.cells
  calc
    _ ≤ 5*n*(w+1)+2*n*(w+1)+n*(2*(w+1)) := Nat.add_le_add (Nat.add_le_add a b) c
    _ = 9*n*(w+1) := by ring
    _ ≤ 9*n*(2^20*n^4) := Nat.mul_le_mul_left _ hw
    _ = (9*2^20)*n^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem convert_spec {x : Encoded z} (h : Fits x n) :
    interpret (convert h.six x).1 = decode x ∧ (convert h.six x).2 ≤ 2^155*n^28 := by
  refine ⟨encode_eq h,?_⟩
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.six
  have ha : (∑ i, (row h.six z.T (x.indices i)).2) ≤ 2^154*n^28 := by
    calc
      _ ≤ ∑ _i : Fin z.cells, slotCost n := Finset.sum_le_sum fun i _ =>
        (row_spec h.six h.t h.act (x.indices i)).2
      _ = z.cells * slotCost n := by simp
      _ ≤ n*(2^154*n^27) := Nat.mul_le_mul h.cells (slotCost_bound n hn)
      _ = _ := by ring
  have hb : 3*scanCost (payloadBits z.m z.l z.cells (operandBits n)) ≤ 2^154*n^28 := by
    rw [scanCost,repeatCost_eq]
    have ht := (payload_bound h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
      (by decide : 5 ≤ 28)))
    omega
  exact (Nat.add_le_add ha hb).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by decide))

open ScoreExecution ScoreBits

theorem tag_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    (StageCost.execute k σ hk hs p).1.tag < 2^operandBits (scale k σ p) := by
  let z := params k σ p
  let n := scale k σ p
  have hd : z.d ≤ n := (EffortCost.bounds k σ p).2.2.1
  have h := parameters_fit k σ p ⟨0,by unfold Params.cells; omega⟩
  have hi : z.cells ≤ n := h.2.2.1
  have hx := (cap_bits z (M:=2^(2*z.d)) (2*n) (by omega)
    (hi.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
    (Nat.pow_le_pow_right (by decide) (by omega))).2
  have hw : 20*(n+1) ≤ operandBits n := width_ge h.1
  have he := build_exact k σ hk hs p
  rw [StageCost.execute_eq k σ hk hs p]
  dsimp only [TableTraffic.execute]
  erw [TableTraffic.output_eq k σ hk hs p]
  dsimp only [emit,evaluate]
  rw [reduceAll_eq he]
  exact ((value_bound _ _ _ he.cap).trans hx).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega : 5*(2*n)+1 < operandBits n))

theorem fits (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    Fits (StageCost.execute k σ hk hs p).1 (scale k σ p) := by
  have h := parameters_fit k σ p ⟨0,by unfold Params.cells; omega⟩
  have he := EffortCost.bounds k σ p
  have hc : coreSize k σ p ≤ scale k σ p := by unfold scale localSize; omega
  unfold coreSize at hc
  dsimp only at hc
  have := width_ge h.1
  refine ⟨h.1,tag_bound k σ hk hs p,?_,?_,?_,h.2.1,?_,he.2.2.2.2,h.2.2.1,?_,?_⟩ <;> omega

def solveBinary (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :=
  let a := StageCost.execute k σ hk hs p
  let b := convert (fits k σ hk hs p).six a.1
  (b.1,a.2+b.2)

theorem binary_solver (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, interpret (solveBinary k σ hk hs p).1 = solve k σ p ∧
      (solveBinary k σ hk hs p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨A,hA⟩ := StageCost.solver_with_stages k σ hk hs
  obtain ⟨B,hB⟩ := scale_bound k σ hk hs
  let C := A+155+28*B
  refine ⟨C+1,fun p => ?_⟩
  obtain ⟨he,hc⟩ := convert_spec (fits k σ hk hs p)
  refine ⟨he.trans (hA p).1,?_⟩
  have hp : p+1 ≤ (p+1)^2 := Nat.le_self_pow (by decide) _
  have ha := (hA p).2.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (show A ≤ C by unfold C; omega)))
  have hb : 2^155*(scale k σ p)^28 ≤ 2^(C*(p+1)^2) := by
    calc
      _ ≤ 2^155*(2^(B*(p+1)))^28 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hB p) _)
      _ = 2^(155+B*(p+1)*28) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have := Nat.mul_le_mul_left B hp
        unfold C
        rw [add_mul (A+155) (28*B),add_mul A 155,mul_assoc 28 B]
        omega
  calc
    _ ≤ 2^(C*(p+1)^2)+2^(C*(p+1)^2) := Nat.add_le_add ha (hc.trans hb)
    _ = 2^(C*(p+1)^2+1) := by rw [pow_succ 2 (C*(p+1)^2),mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [add_mul C 1,one_mul]; omega)

end Witsenhausen.Numeric.OutputWords
