module
public import Witsenhausen.ReceiverIntegral
public import Witsenhausen.ProfileEnergy
public import Witsenhausen.Retained

@[expose] public section
noncomputable section
namespace Witsenhausen.BoundComparison
open MeasureTheory TailEnvelope ProfileEnergy Retained


def lower : ℝ := 0.16692231009554064768261826809585879283
def upper : ℝ := 0.166922310095540647682618268095949385256673596196106783

/-- The comparison is conditional on the retained quadratic data, the penalty
bounds for the two branches and numerical estimates on the Gaussian moments. -/
theorem tail_comparison {J C gain : ℝ} (x r l : Fin 15 → ℝ)
    (G : Fin 15 → Fin 15 → ℝ) (w : Fin 15 → ℝ)
    (hw : ∀ i, 0 < w i) (hg : ∀ i j, 0 ≤ G i j)
    (sym : ∀ i j, G i j = G j i)
    (rows : ∀ i, ∑ j, G i j * w j ≤ (1 - l i) * w i)
    (hl : ∀ i, 0 < l i)
    (hcost : (∑ i, (x i ^ 2 - 2 * r i * x i)) - gain ≤
      (C - reference + 2e-52 + 1e-37) / 2)
    (hgain : gain ≤ ∑ i, ∑ j, G i j * x i * x j)
    (res : (∑ i, (r i)^2 / l i) ≤ 9e-53)
    (margin : 0.00874 ≤ l 7) (hr : r 7 ≤ 1e-27)
    (p Q s q : ℝ → ℝ)
    (hp : ∀ u, HasDerivAt p (-u * p u / 25) u)
    (hQ : ∀ u, HasDerivAt Q (-p u) u)
    (hn : ∀ u, 0 ≤ p u) (L : Fin 116 → ℝ)
    (test : ∀ i, (a - z)^2 ≤ (left i - z)^2 + 25 * L i)
    (risk : ∀ u ∈ Set.Ioo z a, 0 ≤ q u ∧
      (0.99 * (max (s u - m) 0)^2 ≤ q u ∨
      (d ≤ s u ∧ ∀ i, left i ≤ s u → s u < left i + 0.01 → L i ≤ q u)))
    (hi : IntervalIntegrable (fun u => ((u - s u)^2 / 25 + q u) * p u) volume z a)
    (moment : 6.91244123404773e-31 ≤
      2 * (charge p Q z cut m / D + charge p Q cut a a / 25))
    (split : C + 2 * (∫ u in z..a, ((u - s u)^2 / 25 + q u) * p u) ≤ J) :
    lower < J := by
  have core := (ProfileEnergy.extract x r l hl hcost
    (hgain.trans (row_bound G w x l hw hg sym rows)) res 7 margin hr).1
  have tail := oneSided p Q s q hp hQ hn L test risk hi
  unfold reference at core
  unfold lower
  linarith only [split, core, moment, tail]

/-- Transfer a sender price with separate source, aliasing and truncation errors. -/
theorem price_comparison {J price aliasErr source exterior omitted : ℝ}
    (h : J ≤ price + aliasErr + source + exterior + omitted)
    (hprice : price ≤ 0.166922310095540647682618268095949385256673596196106782326)
    (ha : aliasErr ≤ 4.70e-61) (hs : source ≤ 4.65e-60)
    (he : exterior ≤ 3.1345e-55) (ho : omitted ≤ 2.03e-76) :
    J < upper := by
  unfold upper
  linarith

theorem width : 0 < upper - lower ∧ upper - lower < 9.06e-32 ∧
    upper - lower < 0.343 * (priorUpper - 0.1669223100955406476826182680956915487) := by
  norm_num [upper, lower, priorUpper]

theorem rounded {J : ℝ} (lo : lower < J) (hi : J < upper) :
    ⌊J * 10^30 + 1/2⌋ = 166922310095540647682618268096 := by
  unfold lower at lo
  unfold upper at hi
  apply Int.floor_eq_iff.mpr
  constructor <;> norm_num <;> linarith


open SharedRisk ReceiverIntegral

/-- Derive the comparison for a common receiver from the separate source and observation integrals. -/
theorem shared_lower (ν : Measure ℝ) [SFinite ν] (p s : ℝ → ℝ)
    (c k : ℝ → ℝ → ℝ) (decoder : ℝ → ℝ) (J movement : ℝ)
    (d : ∀ᵐ y ∂ν, Slice volume s (c y) (tail p k y))
    (i₁ : Integrable (fun y => risk volume s (c y) (mean volume s (c y))) ν)
    (i₂ : Integrable (fun y => share volume (c y) (tail p k y) *
      risk volume s (tail p k y) (mean volume s (c y))) ν)
    (i₃ : Integrable (fun y => risk volume s (c y) (decoder y)) ν)
    (i₄ : Integrable (fun y => risk volume s (tail p k y) (decoder y)) ν)
    (h : Integrable (Function.uncurry (fun x y => loss p s c k x y * p x))
      ((volume.restrict (Set.uIoc z a)).prod ν))
    (im : IntervalIntegrable (fun x => (x - s x)^2 / 25 * p x) volume z a)
    (ip : IntervalIntegrable (fun x => penalty ν p s c k x * p x) volume z a)
    (full : movement + 2 * ((∫ x in z..a, (x - s x)^2 / 25 * p x) +
      (∫ y, risk volume s (c y) (decoder y) ∂ν) +
      (∫ y, risk volume s (tail p k y) (decoder y) ∂ν)) ≤ J)
    {gain : ℝ} (x r l : Fin 15 → ℝ)
    (G : Fin 15 → Fin 15 → ℝ) (w : Fin 15 → ℝ)
    (hw : ∀ i, 0 < w i) (hg : ∀ i j, 0 ≤ G i j)
    (sym : ∀ i j, G i j = G j i)
    (rows : ∀ i, ∑ j, G i j * w j ≤ (1 - l i) * w i)
    (hl : ∀ i, 0 < l i)
    (hcost : (∑ i, (x i ^ 2 - 2 * r i * x i)) - gain ≤
      ((movement + 2 * (∫ y, risk volume s (c y) (mean volume s (c y)) ∂ν)) - reference + 2e-52 + 1e-37) / 2)
    (hgain : gain ≤ ∑ i, ∑ j, G i j * x i * x j)
    (res : (∑ i, (r i)^2 / l i) ≤ 9e-53)
    (margin : 0.00874 ≤ l 7) (hr : r 7 ≤ 1e-27)
    (Q : ℝ → ℝ)
    (hp : ∀ u, HasDerivAt p (-u * p u / 25) u)
    (hQ : ∀ u, HasDerivAt Q (-p u) u)
    (hn : ∀ u, 0 ≤ p u) (L : Fin 116 → ℝ)
    (test : ∀ i, (a - z)^2 ≤ (left i - z)^2 + 25 * L i)
    (branches : ∀ u ∈ Set.Ioo z a, 0 ≤ penalty ν p s c k u ∧
      (0.99 * (max (s u - m) 0)^2 ≤ penalty ν p s c k u ∨
      (TailEnvelope.d ≤ s u ∧ ∀ i, left i ≤ s u → s u < left i + 0.01 → L i ≤ penalty ν p s c k u)))
    (hi : IntervalIntegrable (fun u => ((u - s u)^2 / 25 + penalty ν p s c k u) * p u) volume z a)
    (moment : 6.91244123404773e-31 ≤
      2 * (charge p Q z cut m / D + charge p Q cut a a / 25)) : lower < J := by
  have split := split_cost ν p s c k decoder J movement d i₁ i₂ i₃ i₄ h im ip full
  exact tail_comparison x r l G w hw hg sym rows hl hcost hgain res margin hr
    p Q s (penalty ν p s c k) hp hQ hn L test branches hi moment split

end Witsenhausen.BoundComparison
