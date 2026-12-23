module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Data.Nat.Pairing

/-!
# Optimal strategies and exact costs in Witsenhausen’s counterexample

The input is σ times a standard Gaussian. An independent standard Gaussian
perturbs the observation. The first action is added to the input and the
second to the resulting state. The effort coefficient is k, not its square.

The first theorem gives a rational series and attaining limits of policies.
The second classifies every optimal pair up to the two relevant null sets.
A bit stream encodes a sequence of coefficients in [−1,1]. The decoder is
a clipped logarithmic derivative with a positive denominator floor. For
each input the first state is the least minimizer of conditional loss.

For positive rational parameters, Numeric.solve_correct fixes the solver
itself. Its finite tables yield the rational costs and policy descriptions
at every positive precision. Numeric.all_solutions uses the corresponding
finite tests to classify optima. No solver or table is supplied as input.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace Witsenhausen

noncomputable def stdGauss : Measure ℝ := gaussianReal 0 1

noncomputable def stdGaussProd : Measure (ℝ × ℝ) := stdGauss.prod stdGauss

def controlAdmissible (σ : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  Measurable u₁ ∧ Measurable u₂ ∧
  Integrable (fun u => (u₁ (σ * u)) ^ 2) stdGauss ∧
  Integrable (fun p : ℝ × ℝ =>
    (σ * p.1 + u₁ (σ * p.1) + u₂ (σ * p.1 + u₁ (σ * p.1) + p.2)) ^ 2) stdGaussProd

noncomputable def controlCost (k σ : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    (k * (u₁ (σ * p.1)) ^ 2 +
      (σ * p.1 + u₁ (σ * p.1) + u₂ (σ * p.1 + u₁ (σ * p.1) + p.2)) ^ 2) ∂stdGaussProd

noncomputable def controlMinCost (k σ : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ u₁ u₂, controlAdmissible σ u₁ u₂ ∧ controlCost k σ u₁ u₂ = c }

noncomputable def BParam (σ : ℝ) : ℕ :=
  Nat.ceil (2 + 2 * σ)

noncomputable def HParam (σ : ℝ) : ℕ :=
  Nat.ceil (2 + 2 * σ + 2 * σ ^ 2)

noncomputable def bitsToReal (b : ℕ → Bool) : ℝ :=
  -1 + 2 * ∑' r : ℕ, if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0

def bitAt (s : ℕ → Bool) (j r : ℕ) : Bool :=
  s (Nat.pair j r)

noncomputable def stringToCode (s : ℕ → Bool) (j : ℕ) : ℝ :=
  bitsToReal (bitAt s j)

noncomputable def weightD (j : ℕ) : ℝ :=
  if j = 0 then 1 else (4 / (Nat.ceil (Real.sqrt j) : ℝ)) ^ j

noncomputable def A_c (c : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' j, weightD j * c j * z ^ j

noncomputable def A_c_deriv (c : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * weightD (j + 1) * c (j + 1) * z ^ j

noncomputable def denomFloor (H y : ℝ) : ℝ :=
  Real.exp (-H * (1 + |y|))

def clip (L x : ℝ) : ℝ :=
  max (-L) (min L x)

def linearEnvelope (B y : ℝ) : ℝ :=
  2 * |y| + B

noncomputable def clippedDecoder (B H : ℝ) (A A' : ℝ → ℝ) (y : ℝ) : ℝ :=
  clip (linearEnvelope B y) (A' y / max (denomFloor H y) (A y))

noncomputable def g_c (B H : ℝ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  clippedDecoder B H (A_c c) (A_c_deriv c) y

noncomputable def R_c (B H : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∫ v : ℝ, (t - g_c B H c (t + v)) ^ 2 ∂stdGauss

def condLoss (k : ℝ) (R : ℝ → ℝ) (x t : ℝ) : ℝ :=
  k * (t - x) ^ 2 + R t

noncomputable def Q_c (k B H : ℝ) (c : ℕ → ℝ) (x t : ℝ) : ℝ :=
  condLoss k (R_c B H c) x t

noncomputable def m_c (k B H : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf (Set.range (Q_c k B H c x))

noncomputable def M_val (k σ B H : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∫ u : ℝ, m_c k B H c (σ * u) ∂stdGauss

noncomputable def f_min (k B H : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf { t : ℝ | IsMinOn (Q_c k B H c x) Set.univ t }

/-- Existence, precision, absolute convergence and attainment for positive real parameters. -/
theorem exact_cost_and_attainment {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    ∃ (v : ℕ → ℚ) (a b : ℕ → ℝ → ℝ),
    -- (A) Rational cost approximation within 2^{-p}
    (∀ p, 1 ≤ p → |(v p : ℝ) - controlMinCost k σ| ≤ (2 : ℝ) ^ (-(p : ℤ))) ∧
    -- (B) Exact minimum expected cost as an absolutely convergent series
    Summable (fun p : ℕ => |(v (p + 2) : ℝ) - (v (p + 1) : ℝ)|) ∧
    (v 1 : ℝ) + ∑' p : ℕ, ((v (p + 2) : ℝ) - (v (p + 1) : ℝ)) =
      controlMinCost k σ ∧
    -- (C) Concrete near-optimal control strategies at every precision p ≥ 1
    (∀ p, 1 ≤ p →
      controlAdmissible σ (a p) (b p) ∧
      controlCost k σ (a p) (b p) ≤
        controlMinCost k σ + (2 : ℝ) ^ (-(p : ℤ))) ∧
    -- (D) Exact optimal control strategies (u₁*, u₂*) as limits of (u₁_seq, u₂_seq)
    (∃ u₁Star u₂Star : ℝ → ℝ,
      controlAdmissible σ u₁Star u₂Star ∧
      controlCost k σ u₁Star u₂Star = controlMinCost k σ ∧
      ({ x : ℝ | ¬ Filter.Tendsto (fun p => a p x) Filter.atTop (nhds (u₁Star x)) }).Countable ∧
      TendstoLocallyUniformly (b) u₂Star Filter.atTop ∧
      Filter.Tendsto
        (fun p => ∫ u, (a p (σ * u) - u₁Star (σ * u)) ^ 2 ∂stdGauss)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun p => ∫ q : ℝ × ℝ,
          (b p (σ * q.1 + a p (σ * q.1) + q.2) -
           u₂Star (σ * q.1 + u₁Star (σ * q.1) + q.2)) ^ 2 ∂stdGaussProd)
        Filter.atTop (nhds 0)) := by
  sorry

/-- All optimal policies agree almost everywhere with a minimizing coded pair, and conversely. -/
theorem optimal_policy_classification {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    {u₁ u₂ : ℝ → ℝ} (ha : controlAdmissible σ u₁ u₂) :
    controlCost k σ u₁ u₂ = controlMinCost k σ ↔
    ∃ s : ℕ → Bool,
      M_val k σ (BParam σ) (HParam σ) (stringToCode s) = controlMinCost k σ ∧
      (∀ᵐ u ∂stdGauss, σ*u + u₁ (σ*u) =
        f_min k (BParam σ) (HParam σ) (stringToCode s) (σ*u)) ∧
      (∀ᵐ y ∂volume, -u₂ y = g_c (BParam σ) (HParam σ) (stringToCode s) y) := by
  sorry

/-! ## Finite codes and table minimization -/

abbrev RectIdx (m l : ℕ) := Fin (m + 1) → Fin (2 ^ l)

noncomputable def repCoord (l : ℕ) (idx : Fin (2 ^ l)) : ℝ :=
  -1 + (2 * (idx.val : ℝ) + 1) * (2 : ℝ) ^ (-(l : ℤ))

noncomputable def repCode (m l : ℕ) (r : RectIdx m l) (j : ℕ) : ℝ :=
  if h : j < m + 1 then repCoord l (r ⟨j, h⟩) else 0

lemma rectIdx_univ_nonempty (m l : ℕ) :
    (Finset.univ : Finset (RectIdx m l)).Nonempty :=
  ⟨fun _ => ⟨0, Nat.two_pow_pos l⟩, Finset.mem_univ _⟩

def prefixVal (h : ℕ) (s : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range h, if s i then 2 ^ (h - 1 - i) else 0

lemma prefixVal_zero (s : ℕ → Bool) : prefixVal 0 s = 0 := by
  simp [prefixVal]

lemma prefixVal_succ (h : ℕ) (s : ℕ → Bool) :
    prefixVal (h + 1) s = 2 * prefixVal h s + if s h then 1 else 0 := by
  unfold prefixVal
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < h := Finset.mem_range.mp hi
    cases s i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    have hexp : h + 1 - 1 - i = (h - 1 - i) + 1 := by omega
    rw [hexp, pow_succ']
  · simp

lemma prefixVal_lt (h : ℕ) (s : ℕ → Bool) : prefixVal h s < 2 ^ h := by
  induction h with
  | zero => simp [prefixVal_zero]
  | succ h ih =>
    rw [prefixVal_succ, pow_succ']
    cases s h <;> simp <;> omega

def maxH (H : ℕ → ℕ) (p : ℕ) : ℕ :=
  (Finset.range (p + 1)).sup H

def natToBits (L k : ℕ) (i : ℕ) : Bool :=
  if i < L then Nat.testBit k (L - 1 - i) else false

def scanPrefix (accept : ℕ → Bool) (start : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if accept start then some start else scanPrefix accept (start+1) n

def prefixIndex (H : ℕ → ℕ) (test : ℕ → (ℕ → Bool) → Bool) (p : ℕ) : Option ℕ :=
  let L := maxH H p
  scanPrefix (fun k => (List.range (p+1)).all (fun q => test q (natToBits L k))) 0 (2^L)

def prefixSearch (H : ℕ → ℕ) (test : ℕ → (ℕ → Bool) → Bool) (p : ℕ) : ℕ → Bool :=
  natToBits (maxH H p) ((prefixIndex H test p).getD 0)

namespace RationalTables

variable {n t m l : ℕ}

def minimum (ht : 0 < t) (f : Fin t → ℚ) : ℚ :=
  Finset.univ.inf' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ f

theorem attainable (ht : 0 < t) (f : Fin t → ℚ) :
    (Finset.univ.filter fun j => f j = minimum ht f).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.univ : Finset (Fin t)).Nonempty from ⟨⟨0, ht⟩, Finset.mem_univ _⟩) f
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩

def action (ht : 0 < t) (f : Fin t → ℚ) : Fin t :=
  let v := minimum ht f
  (Finset.univ.filter fun j => f j = v).min' (by simpa [v] using attainable ht f)

structure Data (n t m l : ℕ) where
  ht : 0 < t
  w : Fin n → ℚ
  a : Fin n → Fin t → ℚ
  h : RectIdx m l → Fin t → Fin n → ℚ

section
variable (d : Data n t m l)

def row (r : RectIdx m l) (i : Fin n) (j : Fin t) : ℚ :=
  d.a i j + ∑ q : Fin n, d.w q * d.h r j q

def policy (r : RectIdx m l) (i : Fin n) : Fin t :=
  action d.ht (row d r i)

def score (r : RectIdx m l) : ℚ :=
  ∑ i : Fin n, d.w i * minimum d.ht (row d r i)

def value : ℚ := Finset.univ.inf' (rectIdx_univ_nonempty m l) (score d)

def pass (p : ℕ) (r : RectIdx m l) : Bool :=
  decide (score d r ≤ value d + 8 * ((2 : ℚ) ^ (-(p : ℤ)) / 32))

end

/-! Each stage tests only a finite prefix. Select the first prefix passing all tests through p. -/

structure Stage where
  n : ℕ
  t : ℕ
  m : ℕ
  l : ℕ
  data : Data n t m l

def Stage.rect (a : Stage) (s : ℕ → Bool) : RectIdx a.m a.l :=
  fun j => ⟨prefixVal a.l (bitAt s j.val), prefixVal_lt _ _⟩

def horizon (a : ℕ → Stage) (p : ℕ) : ℕ :=
  if p = 0 then 0 else
    ((Finset.range ((a p).m + 1)).sup fun j =>
      (Finset.range (a p).l).sup fun r => Nat.pair j r) + 1

def passes (a : ℕ → Stage) (p : ℕ) (s : ℕ → Bool) : Bool :=
  if p = 0 then true else pass (a p).data p ((a p).rect s)

def selectBits (a : ℕ → Stage) (p : ℕ) : ℕ → Bool :=
  prefixSearch (horizon a) (passes a) p

def selectRect (a : ℕ → Stage) (p : ℕ) : RectIdx (a p).m (a p).l :=
  (a p).rect (selectBits a p)

end RationalTables

namespace DyadicRounding

def lower (d : ℕ) (a : ℚ) : ℚ :=
  max 0 ((⌊a * 2^d⌋ : ℤ) / (2^d : ℚ))

def precision (tol : ℚ) : ℕ :=
  let n := ⌊1 / tol⌋₊
  if n = 0 then 0 else n.log2 + 1

end DyadicRounding

def weightRat (j : ℕ) : ℚ :=
  if j = 0 then 1 else (4 / ((Nat.sqrt (j-1)+1 : ℕ) : ℚ)) ^ j

def repCoordRat (l : ℕ) (idx : Fin (2^l)) : ℚ :=
  -1 + (2 * (idx.val : ℚ) + 1) / (2 : ℚ)^l

def repCodeRat (m l : ℕ) (r : RectIdx m l) (j : ℕ) : ℚ :=
  if h : j < m + 1 then repCoordRat l (r ⟨j,h⟩) else 0

namespace Numeric

/-! ## Truncation, mesh size and dyadic precision -/

structure Params where
  B : ℕ
  H : ℕ
  R : ℕ
  T : ℕ
  S : ℕ
  W : ℕ
  m : ℕ
  l : ℕ
  nu : ℕ
  nt : ℕ
  d : ℕ

def weight (j : ℕ) : ℚ :=
  if j = 0 then 1 else (4 / ((Nat.sqrt (j-1) + 1 : ℕ) : ℚ)) ^ j

def ceilQ (x : ℚ) : ℕ := x.ceil.toNat

def depth (x : ℚ) : ℕ := x.floor.toNat.log2 + if x < 1 then 0 else 1

def riskBound (B : ℕ) : ℕ := 8 + 2*B^2

def actionCutoff (k σ : ℚ) (B R : ℕ) : ℕ :=
  let a := 2*σ*R+1
  let q := (riskBound B : ℚ)/k
  (a.num.toNat + Nat.sqrt ((q*a.den^2).floor.toNat)) / a.den + 1

def tailFactor (k σ : ℚ) (B T : ℕ) : ℚ :=
  3*k*σ^2+2*riskBound B+54*(T:ℚ)^2+6*(B:ℚ)^2+36

def tolerance (p : ℕ) : ℚ := 1/(32*2^p)

def first (test : ℕ → Bool) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => if test a then a else first test (a+1) n

def radius (k σ : ℚ) (B p : ℕ) : ℕ :=
  let f := fun n => tailFactor k σ B (actionCutoff k σ B (2*n)) / tolerance p
  2 * first (fun n => decide (f n < 2^(n^2))) 1 (depth (f 1) + 2)

def tailK (m : ℕ) : ℚ := (((m:ℚ)+3)^2+2)/2^m

def normBound (S m : ℕ) : ℚ :=
  1 + (∑ j ∈ Finset.range (m+1), ((j:ℚ)+1)^2 * weight j * (S:ℚ)^j) + tailK m

def b0 (H S : ℕ) : ℚ := 1 / 2^(2*H*(1+S))

def amplification (H S m : ℕ) : ℚ :=
  let b := b0 H S
  1/b + normBound S m / b^2

def order (H S W p : ℕ) : ℕ :=
  let base := 64*(S+1)^2
  let f := fun n => 8*(W:ℚ)*amplification H S n / tolerance p
  first (fun n => decide (f n * ((n:ℚ)+2) < 2^n)) base (2*depth (f base)+8)

def digits (H S W p m : ℕ) : ℕ :=
  depth (8*(W:ℚ)*amplification H S m * normBound S m / tolerance p)

def meshDepth (k σ : ℚ) (p H R T S W m : ℕ) : ℕ :=
  let K := normBound S m
  let b := b0 H S
  let G := 2 + K/b + K*(K+H)/b^2
  let E := 2*k*(T+σ*R)*(1+σ)+2*W*(1+2*G)
  depth (4*E/tolerance p)

def params (k σ : ℚ) (p : ℕ) : Params :=
  let B := ceilQ (2+2*σ)
  let H := ceilQ (2+2*σ+2*σ^2)
  let R := radius k σ B p
  let T := actionCutoff k σ B R
  let S := T+R
  let W := 3*T+2*R+B+1
  let m := order H S W p
  let l := digits H S W p m
  let shift := 2^(meshDepth k σ p H R T S W m)
  let nu := 2*R*shift
  let nt := 2*T*shift
  let P := k*(T+σ*R)^2+(W:ℚ)^2
  let d := depth (128*nu*(P+1)/tolerance p)
  ⟨B,H,R,T,S,W,m,l,nu,nt,d⟩

/-! ## Rational enclosures for Gaussian masses and decoder losses -/

def seriesE {K : Type} [Field K] (x : K) : ℕ → K
  | 0 => 1
  | n+1 => seriesE x n + (-x)^(n+1) / (n+1).factorial

def expNegBounds (x : ℚ) (q : ℕ) : ℚ × ℚ :=
  (max 0 (seriesE x (2*q+1)), seriesE x (2*q))

def seriesA {K : Type} [Field K] (x : K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n+1), (-1:K)^i * x^(2*i+1) / (↑(2*i+1 : ℕ) : K)

def piBounds (q : ℕ) : ℚ × ℚ :=
  (16 * seriesA (5:ℚ)⁻¹ (2*q+1) - 4 * seriesA (239:ℚ)⁻¹ (2*q),
   16 * seriesA (5:ℚ)⁻¹ (2*q) - 4 * seriesA (239:ℚ)⁻¹ (2*q+1))

def sqrtFloor (x : ℚ) (q : ℕ) : ℚ :=
  Nat.sqrt ⌊x * (2^q : ℚ)^2⌋₊ / (2^q : ℚ)

def normalizer (q : ℕ) : ℚ × ℚ :=
  let z := piBounds q
  (max 1 (sqrtFloor (2*z.1) q), sqrtFloor (2*z.2) q + 1 / (2^q : ℚ))

def primitiveE {K : Type} [Field K] (x : K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n+1), (-1/2:K)^i / i.factorial * x^(2*i+1) / (↑(2*i+1 : ℕ) : K)

def massBounds (a b : ℚ) (q : ℕ) : ℚ × ℚ :=
  let d := normalizer q
  let moment := fun n => primitiveE b n - primitiveE a n
  (max 0 (moment (2*q+1) / d.2), min 1 (moment (2*q) / d.1))

def poly {m l : ℕ} (r : RectIdx m l) (y : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (m+1), weightRat j * repCodeRat m l r j * y ^ j

def derivPoly {m l : ℕ} (r : RectIdx m l) (y : ℚ) : ℚ :=
  ∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℚ) * weightRat (j+1) *
    repCodeRat m l r (j+1) * y ^ j

def clipped (L x : ℚ) : ℚ := max (-L) (min L x)

def quotientBounds (L A D lo hi : ℚ) : ℚ × ℚ :=
  (clipped L (min (D / max lo A) (D / max hi A)),
   clipped L (max (D / max lo A) (D / max hi A)))

def squareBounds (t : ℚ) (g : ℚ × ℚ) : ℚ × ℚ :=
  ((max 0 (max (t-g.2) (g.1-t)))^2, (max (t-g.1) (g.2-t))^2)

open RationalTables

def mid (L : ℕ) {n : ℕ} (i : Fin n) : ℚ :=
  -(L:ℚ) + (i.val + 1/2 : ℚ) * (2 * L / n)

def decoder {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (y : ℚ) (q : ℕ) : ℚ × ℚ :=
  let L := 2 * |y| + B
  let b := expNegBounds (H * (1 + |y|)) q
  if 0 < b.1 then quotientBounds L (poly r y) (derivPoly r y) b.1 b.2
  else (-L,L)

def noiseLoss {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (t v : ℚ) (q : ℕ) :=
  squareBounds t (decoder B H r (t+v) q)

def Params.cells (z : Params) := max 1 z.nu

def Params.actions (z : Params) := max 1 z.nt

def halfFloor (x : ℚ) : ℚ := 1 / (2 * 3^⌈x⌉₊)

def noiseDegree {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (t v : ℚ) (d : ℕ) : ℕ :=
  let x := (H:ℚ) * (1 + |t+v|)
  let L := 2 * |t+v| + B
  let C := 2 * (|t|+L) * (|derivPoly r (t+v)| / (halfFloor x)^2)
  max ⌈6*x⌉₊ (DyadicRounding.precision (min (halfFloor x) ((1 / 2^d) / (C+1))))

def massDegree (a b : ℚ) (d : ℕ) : ℕ :=
  max ⌈3*a^2⌉₊ (max ⌈3*b^2⌉₊ (d+6))

def massEntry (R : ℕ) {n : ℕ} (i : Fin n) (d : ℕ) : ℚ :=
  let a := mid R i - R/(n:ℚ)
  let b := mid R i + R/(n:ℚ)
  DyadicRounding.lower d (massBounds a b (massDegree a b d)).1

/-! ## The finite solver and the controls represented by its answer -/

structure Answer where
  cost : ℚ
  B : ℕ
  H : ℕ
  R : ℕ
  m : ℕ
  l : ℕ
  rectangle : RectIdx m l
  rows : List ℚ

def solveTables (a : ℕ → Stage) (B H R T p : ℕ) : Answer :=
  let r := selectRect a p
  let z := a p
  ⟨value z.data, B, H, R, z.m, z.l, r,
    List.ofFn fun i => mid T (policy z.data r i)⟩

def adaptiveData (z : Params) (k σ : ℚ) :
    Data z.cells z.actions z.m z.l :=
  ⟨by unfold Params.actions; omega,
    fun i => massEntry z.R i z.d,
    fun i j => DyadicRounding.lower z.d (k * (mid z.T j - σ * mid z.R i)^2),
    fun r j i =>
      let t := mid z.T j
      let v := mid z.R i
      let q := noiseDegree z.B z.H r t v z.d
      DyadicRounding.lower z.d (noiseLoss z.B z.H r t v q).1⟩

def adaptiveStage (k σ : ℚ) (p : ℕ) : Stage :=
  ⟨_,_,_,_, adaptiveData (params k σ p) k σ⟩

def solve (k σ : ℚ) (p : ℕ) : Answer :=
  let z := params k σ p
  solveTables (adaptiveStage k σ) z.B z.H z.R z.T p

namespace Answer

noncomputable def first (a : Answer) (σ x : ℝ) : ℝ :=
  (if x / σ ∈ Set.Icc (-(a.R:ℝ)) (a.R:ℝ) then
    ((a.rows[min ⌊(x/σ + a.R) / (2 * a.R / (a.rows.length:ℝ))⌋₊ (a.rows.length-1)]?.getD 0 : ℚ) : ℝ)
   else 0) - x

noncomputable def second (a : Answer) (y : ℝ) : ℝ :=
  -g_c a.B a.H (repCode a.m a.l a.rectangle) y

end Answer

/-- The specified solver achieves the error bounds, converges to an optimum and tests minimizing codes. -/
theorem solve_correct (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    (∀ p, 1 ≤ p → |((solve k σ p).cost : ℝ) - controlMinCost k σ| ≤ (2 : ℝ) ^ (-(p : ℤ))) ∧

    Summable (fun p : ℕ => |((solve k σ (p+2)).cost : ℝ) - ((solve k σ (p+1)).cost : ℝ)|) ∧
    ((solve k σ 1).cost : ℝ) + ∑' p : ℕ, (((solve k σ (p+2)).cost : ℝ) - ((solve k σ (p+1)).cost : ℝ)) =
      controlMinCost k σ ∧

    (∀ p, 1 ≤ p →
      controlAdmissible σ ((solve k σ p).first σ) ((solve k σ p).second) ∧
      controlCost k σ ((solve k σ p).first σ) ((solve k σ p).second) ≤
        controlMinCost k σ + (2 : ℝ) ^ (-(p : ℤ))) ∧

    (∃ u₁Star u₂Star : ℝ → ℝ,
      controlAdmissible σ u₁Star u₂Star ∧
      controlCost k σ u₁Star u₂Star = controlMinCost k σ ∧
      ({ x : ℝ | ¬ Filter.Tendsto (fun p => (solve k σ p).first σ x) Filter.atTop (nhds (u₁Star x)) }).Countable ∧
      TendstoLocallyUniformly ((fun p => (solve k σ p).second)) u₂Star Filter.atTop ∧
      Filter.Tendsto
        (fun p => ∫ u, ((solve k σ p).first σ ((σ:ℝ) * u) - u₁Star ((σ:ℝ) * u)) ^ 2 ∂stdGauss)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun p => ∫ q : ℝ × ℝ,
          ((solve k σ p).second ((σ:ℝ) * q.1 + (solve k σ p).first σ ((σ:ℝ) * q.1) + q.2) -
           u₂Star ((σ:ℝ) * q.1 + u₁Star ((σ:ℝ) * q.1) + q.2)) ^ 2 ∂stdGaussProd)
        Filter.atTop (nhds 0)) ∧

    (∀ s : ℕ → Bool,
      M_val k σ (BParam σ) (HParam σ) (stringToCode s) = controlMinCost k σ ↔
      ∀ p, RationalTables.passes (adaptiveStage k σ) p s = true) := by
  sorry

/-- The computed tests classify every admissible optimal pair up to null sets. -/
theorem all_solutions (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ)
    {u₁ u₂ : ℝ → ℝ} (ha : controlAdmissible σ u₁ u₂) :
    controlCost k σ u₁ u₂ = controlMinCost k σ ↔
    ∃ s : ℕ → Bool, (∀ p, RationalTables.passes (adaptiveStage k σ) p s = true) ∧
      (∀ᵐ u ∂stdGauss, (σ:ℝ)*u + u₁ ((σ:ℝ)*u) =
        f_min k (BParam σ) (HParam σ) (stringToCode s) ((σ:ℝ)*u)) ∧
      (∀ᵐ y ∂volume, -u₂ y = g_c (BParam σ) (HParam σ) (stringToCode s) y) := by
  sorry

def Answer.firstControl (a : Answer) (σ x : ℚ) : ℚ :=
  (if |x/σ| ≤ a.R then
    a.rows[min ⌊(x/σ + a.R) / (2 * a.R / (a.rows.length:ℚ))⌋₊ (a.rows.length-1)]?.getD 0
   else 0) - x

def Answer.secondControl (a : Answer) (y : ℚ) (q : ℕ) : ℚ × ℚ :=
  let b := decoder a.B a.H a.rectangle y q
  (-b.2, -b.1)

/-- Degree sufficient for absolute error below 2^(-d) in the second action. -/
def Answer.evaluationDegree (a : Answer) (y : ℚ) (d : ℕ) : ℕ :=
  let x := (a.H : ℚ) * (1 + |y|)
  let h := halfFloor x
  let C := |derivPoly a.rectangle y| / h^2
  max ⌈6*x⌉₊ (DyadicRounding.precision (min h ((1 / 2^d) / (C+1))))

/-- Evaluate the finite first action exactly and enclose the second at rational inputs.
The width bounds evaluation error for this stage, not its distance to the limiting policy. -/
theorem evaluate_controls (a : Answer) (σ x y : ℚ) (d : ℕ) :
    let z := a.secondControl y (a.evaluationDegree y d)
    (a.firstControl σ x : ℝ) = a.first σ x ∧
    (z.1 : ℝ) ≤ a.second y ∧ a.second y ≤ (z.2 : ℝ) ∧
    z.2 - z.1 < 1 / 2^d := by
  sorry

open RationalTables

/-- Defining equations for every implementation whose generated auxiliary names can
depend on module boundaries. Both recursions have base and successor equations.
The rectangle equation fixes every coordinate and the table equation fixes all
three entry functions. -/
theorem construction_equations :
    (∀ b : ℕ → Bool, bitsToReal b =
      -1 + 2 * ∑' r : ℕ, if b r then (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) else 0) ∧
    (∀ B y : ℝ, linearEnvelope B y = 2 * |y| + B) ∧
    (∀ (a : Stage) (s : ℕ → Bool) (j : Fin (a.m+1)),
      (a.rect s j).val = prefixVal a.l (bitAt s j.val)) ∧
    (∀ (test : ℕ → Bool) (i : ℕ), first test i 0 = i) ∧
    (∀ (test : ℕ → Bool) (i n : ℕ),
      first test i (n+1) = if test i then i else first test (i+1) n) ∧
    (∀ (K : Type) [Field K] (x : K), seriesE x 0 = 1) ∧
    (∀ (K : Type) [Field K] (x : K) (n : ℕ),
      seriesE x (n+1) = seriesE x n + (-x)^(n+1) / (n+1).factorial) ∧
    (∀ (K : Type) [Field K] (x : K) (n : ℕ), primitiveE x n =
      ∑ i ∈ Finset.range (n+1), (-1/2:K)^i / i.factorial * x^(2*i+1) / (↑(2*i+1 : ℕ) : K)) ∧
    (∀ (z : Params) (k σ : ℚ),
      let table := adaptiveData z k σ
      (∀ i, table.w i = massEntry z.R i z.d) ∧
      (∀ i j, table.a i j =
        DyadicRounding.lower z.d (k * (mid z.T j - σ * mid z.R i)^2)) ∧
      (∀ r j i, table.h r j i =
        let t := mid z.T j
        let v := mid z.R i
        let q := noiseDegree z.B z.H r t v z.d
        DyadicRounding.lower z.d (noiseLoss z.B z.H r t v q).1)) ∧
    (∀ (a : Answer) (σ x : ℝ), a.first σ x =
      (if x / σ ∈ Set.Icc (-(a.R:ℝ)) (a.R:ℝ) then
        ((a.rows[min ⌊(x/σ + a.R) / (2 * a.R / (a.rows.length:ℝ))⌋₊ (a.rows.length-1)]?.getD 0 : ℚ) : ℝ)
       else 0) - x) := by
  sorry

end Numeric

/-- At effort coefficient 1/25 and source standard deviation 5, the global
minimum lies strictly between the two certified decimal bounds. -/
theorem sharp_benchmark :
    0.15619554276 < controlMinCost (1/25) 5 ∧
    controlMinCost (1/25) 5 < 0.16692231010363374877 := by
  sorry

end Witsenhausen
