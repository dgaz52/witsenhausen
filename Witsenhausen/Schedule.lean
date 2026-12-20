module

public import Witsenhausen.AdaptiveSolver

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
namespace Witsenhausen.FiniteRule

structure Schedule (k σ : ℝ) (p : ℕ) where
  R : ℕ
  T : ℕ
  ρ : ℝ
  a : RationalTables.Stage
  hR : 2 ≤ R
  hT : 0 < T
  hn : 0 < a.n
  hcut : 0 < k → 0 < σ → 2 * σ * R + Real.sqrt (DParam σ / k) + 1 < T
  tail : 0 < k → 0 < σ →
    (3*k*σ^2+2*DParam σ+54*(T:ℝ)^2+6*(BParam σ:ℝ)^2+36) *
      Real.exp (-((R:ℝ)^2)/4) < stageEta p
  hm : 64 * (((T+R:ℕ):ℝ) + 1)^2 ≤ (a.m:ℝ)
  hl : 1 ≤ a.l
  err :
    let S := ((T+R:ℕ):ℝ)
    let W := ((3*T+2*R+BParam σ+1:ℕ):ℝ)
    let K := K_bound S a.m
    let b := denomFloor (HParam σ) S
    2*W*(b⁻¹+K*b⁻¹^2)*(2*((a.m:ℝ)+2)*(1/2:ℝ)^a.m+K*(2:ℝ)^(1-(a.l:ℤ))) < stageEta p
  hρ : 0 < ρ
  mesh : 0 ≤ k → 0 ≤ σ →
    let S := ((T+R:ℕ):ℝ)
    let W := ((3*T+2*R+BParam σ+1:ℕ):ℝ)
    let K := K_bound S a.m
    let b := denomFloor (HParam σ) S
    let G := 2+K/b+K*(K+(HParam σ:ℝ))/b^2
    4*(2*k*(T+σ*R)*(1+σ)+2*W*(1+2*G))*ρ < stageEta p
  hu : 2*(R:ℝ)/a.n ≤ ρ
  ht : 2*(T:ℝ)/a.t ≤ ρ
  mass : ∀ i : Fin a.n,
    let P := k*((T:ℝ)+σ*R)^2+(((3*T+2*R+BParam σ+1:ℕ):ℝ))^2
    let μ := (stdGauss (cellSet R a.n i)).toReal
    0 ≤ (a.data.w i:ℝ) ∧ (a.data.w i:ℝ) ≤ μ ∧
    μ - (a.data.w i:ℝ) < stageEta p / (8*(max 0 P+1)*a.n)
  effort : ∀ i j, |(a.data.a i j:ℝ) - aBox k σ (cellMid R a.n i) (cellMid T a.t j)| < stageEta p/8
  noise : ∀ r j i,
    let t := cellMid T a.t j
    |(a.data.h r j i:ℝ) - (t - g_c (BParam σ) (HParam σ)
      (repCode a.m a.l r) (t+cellMid R a.n i))^2| < stageEta p/8

class Family where
  pick : ∀ (k σ : ℝ) (p : ℕ), Schedule k σ p

end Witsenhausen.FiniteRule
