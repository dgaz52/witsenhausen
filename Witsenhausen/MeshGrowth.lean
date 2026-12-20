module

public import Witsenhausen.Growth

@[expose] public section


namespace Witsenhausen.Numeric

/-- For a fixed exponent unit n, expenditure of c units bounds x by 2^(c*n). -/
private structure Bound (x : ℚ) (n c : ℕ) : Prop where
  nn : 0 ≤ x
  le : x ≤ 2^(c*n)
  pos : 1 ≤ n

private lemma Bound.mul {x y : ℚ} {n c d : ℕ} (hx : Bound x n c) (hy : Bound y n d) :
    Bound (x*y) n (c+d) := by
  refine ⟨mul_nonneg hx.nn hy.nn, ?_, hx.pos⟩
  rw [add_mul, pow_add]
  exact mul_le_mul hx.le hy.le hy.nn (by positivity)

private lemma Bound.sq {x : ℚ} {n c : ℕ} (hx : Bound x n c) : Bound (x^2) n (c+c) := by
  rw [pow_two]
  exact hx.mul hx

private lemma Bound.add {x y : ℚ} {n c d : ℕ} (hx : Bound x n c) (hy : Bound y n d) :
    Bound (x+y) n (c+d+1) := by
  refine ⟨add_nonneg hx.nn hy.nn, ?_, hx.pos⟩
  have he : x ≤ 2^((c+d)*n) := hx.le.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega)))
  have hf : y ≤ 2^((c+d)*n) := hy.le.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega)))
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
    (show (c+d)*n+1 ≤ (c+d+1)*n by rw [add_mul _ 1, one_mul]; exact Nat.add_le_add_left hx.pos _))
  rw [pow_succ]
  linarith

private lemma Bound.depth_le {x : ℚ} {n c : ℕ} (hx : Bound x n c) : depth x ≤ (c+1)*n := by
  rw [depth_spec]
  apply hx.le.trans_lt
  exact pow_lt_pow_right₀ (by norm_num) (by rw [add_mul, one_mul]; have := hx.pos; omega)

private lemma bn {x n : ℕ} (hn : 1 ≤ n) (hx : x ≤ n) : Bound (x:ℚ) n 1 := by
  refine ⟨by positivity, ?_, hn⟩
  rw [one_mul]
  exact_mod_cast hx.trans (Nat.lt_two_pow_self (n:=n)).le

private lemma bc {x n : ℕ} (hn : 1 ≤ n) : Bound ((2:ℚ)^x) n x :=
  ⟨by positivity, pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right x hn), hn⟩

private lemma bp {x n : ℕ} (hn : 1 ≤ n) (hx : x ≤ n) : Bound ((2:ℚ)^x) n 1 :=
  ⟨by positivity, pow_le_pow_right₀ (by norm_num) (by simpa using hx), hn⟩

private lemma mesh_aux (k σ : ℚ) (p H R T S W m n : ℕ)
    (hn : 1 ≤ n) (hp : p ≤ n) (hh : H ≤ n) (hr : R ≤ n) (ht : T ≤ n) (hw : W ≤ n)
    (hk : Bound k n 1) (hs : Bound σ n 1)
    (hnorm : normExponent S ≤ n) (hb : 2*H*(1+S) ≤ n)
    (hm : 64*(S+1)^2 ≤ m) :
    let z := meshDepth k σ p H R T S W m
    let u := 2*R*2^z
    let t := 2*T*2^z
    let d := depth (128*(u:ℚ)*(k*(T+σ*R)^2+(W:ℚ)^2+1)/tolerance p)
    u ≤ 2^(100*n) ∧ t ≤ 2^(100*n) ∧ d ≤ 100*n := by
  have h1 : Bound 1 n 1 := by simpa using bn hn hn
  have h2 : Bound 2 n 1 := by simpa using (bc (x:=1) hn)
  have h4 : Bound 4 n 2 := by convert bc (x:=2) hn using 1; norm_num
  have h32 : Bound 32 n 5 := by convert bc (x:=5) hn using 1; norm_num
  have h128 : Bound 128 n 7 := by convert bc (x:=7) hn using 1; norm_num
  have hK : Bound (normBound S m) n 1 := by
    refine ⟨?_, (norm_growth S m hm).trans (bp hn hnorm).le, hn⟩
    unfold normBound tailK
    have hw' (j : ℕ) : 0 ≤ weight j := by unfold weight; split <;> positivity
    have hsum : 0 ≤ ∑ j ∈ Finset.range (m+1), ((j:ℚ)+1)^2 * weight j * (S:ℚ)^j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hw' j)) (by positivity)
    positivity
  have hbi : Bound (b0 H S)⁻¹ n 1 := by
    rw [b0, one_div, inv_inv]
    exact bp hn hb
  have htol : Bound (tolerance p)⁻¹ n (5+1) := by
    rw [tolerance, one_div, inv_inv]
    exact h32.mul (bp hn hp)
  have hg := (h2.add (hK.mul hbi)).add ((hK.mul (hK.add (bn hn hh))).mul hbi.sq)
  have htr := (bn hn ht).add (hs.mul (bn hn hr))
  have he := (((h2.mul hk).mul htr).mul (h1.add hs)).add
    ((h2.mul (bn hn hw)).mul (h1.add (h2.mul hg)))
  have hz : meshDepth k σ p H R T S W m ≤ 40*n := by
    unfold meshDepth
    simp only [div_eq_mul_inv, ← inv_pow]
    apply le_trans ((h4.mul he).mul htol).depth_le
    exact Nat.mul_le_mul_right n (by decide)
  have hshift : Bound ((2:ℚ)^(meshDepth k σ p H R T S W m)) n 40 :=
    ⟨by positivity, pow_le_pow_right₀ (by norm_num) hz, hn⟩
  have hu := (h2.mul (bn hn hr)).mul hshift
  have ht' := (h2.mul (bn hn ht)).mul hshift
  have hd := (((h128.mul hu).mul (((hk.mul htr.sq).add (bn hn hw).sq).add h1)).mul htol).depth_le
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast hu.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by decide : 1+1+40 ≤ 100)))
  · exact_mod_cast ht'.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by decide : 1+1+40 ≤ 100)))
  · rw [div_eq_mul_inv]
    push_cast
    exact hd.trans (Nat.mul_le_mul_right n (by decide))

end Witsenhausen.Numeric

namespace Witsenhausen.Numeric

def meshConstant (k σ : ℚ) (B H : ℕ) : ℕ :=
  100 * (growthConstant k σ B H + depth k + depth σ + H + 1)

/-- The two grid cardinalities are singly exponential, and the dyadic
precision is linear, uniformly over all stages of a fixed instance. -/
theorem mesh_growth (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ E : ℕ, ∀ p : ℕ, (params k σ p).nu ≤ 2^(E*(p+1)) ∧
      (params k σ p).nt ≤ 2^(E*(p+1)) ∧ (params k σ p).d ≤ E*(p+1) := by
  let B := ceilQ (2+2*σ)
  let H := ceilQ (2+2*σ+2*σ^2)
  refine ⟨meshConstant k σ B H, fun p => ?_⟩
  let R := radius k σ B p
  let T := actionCutoff k σ B R
  let S := T+R
  let W := 3*T+2*R+B+1
  let m := order H S W p
  let c := growthConstant k σ B H + depth k + depth σ + H + 1
  let n := c * (p+1)
  have hc : c ≤ n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hp : p+1 ≤ n := Nat.le_mul_of_pos_left _ (show 0 < c by omega)
  have hn : 1 ≤ n := by omega
  have hg : indexBudget H S W p ≤ n :=
    (budget_growth k σ hk hs B H p).trans (Nat.mul_le_mul_right (p+1) (by omega : growthConstant k σ B H ≤ c))
  unfold indexBudget factorExponent ampExponent at hg
  have hb : 2*H*(1+S) ≤ n := by omega
  have hw : W ≤ n := by omega
  have hnorm : normExponent S ≤ n := by omega
  have hk' : Bound k n 1 :=
    ⟨hk.le, ((depth_spec k _).mp le_rfl).le.trans (bp hn (by omega : depth k ≤ n)).le, hn⟩
  have hs' : Bound σ n 1 :=
    ⟨hs.le, ((depth_spec σ _).mp le_rfl).le.trans (bp hn (by omega : depth σ ≤ n)).le, hn⟩
  rw [meshConstant, mul_assoc]
  exact mesh_aux k σ p H R T S W m n hn (by omega) (by omega) (by omega) (by omega) hw
    hk' hs' hnorm hb (order_spec H S W p).1

end Witsenhausen.Numeric
