module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Transfer a uniform quadrature estimate through optimal receiver refitting. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace Witsenhausen.Transfer

def score (p m a : ℝ) := 2*a*m-a^2*p
def gain (p m : ℝ) := m^2/p

theorem optimal {p : ℝ} (hp : 0 < p) (m a : ℝ) :
    score p m a ≤ gain p m := by
  unfold score gain
  rw [le_div_iff₀ hp]
  nlinarith only [sq_nonneg (m-a*p)]

theorem attains {p : ℝ} (hp : 0 < p) (m : ℝ) :
    score p m (m/p) = gain p m := by
  unfold score gain
  field_simp
  ring

theorem transfer {p m q n e : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hn : |n| ≤ 77*q)
    (test : ∀ a : ℝ, |a| ≤ 77 → score q n a ≤ score p m a + e) :
    gain q n ≤ gain p m + e := by
  have h : |n/q| ≤ 77 := by
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    exact hn
  rw [← attains hq n]
  exact (test _ h).trans (add_le_add_left (optimal hp m _) _)

theorem transfer_abs {p m q n e : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : |m| ≤ 77*p) (hn : |n| ≤ 77*q)
    (test : ∀ a : ℝ, |a| ≤ 77 → |score q n a - score p m a| ≤ e) :
    |gain q n - gain p m| ≤ e := by
  have h₁ := transfer hp hq hn (m := m) (e := e)
    (fun a ha => by linarith only [(abs_le.mp (test a ha)).2])
  have h₂ := transfer hq hp hm (m := n) (e := e)
    (fun a ha => by linarith only [(abs_le.mp (test a ha)).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def nodeError : ℝ := 19*10^7/5^100

/-- The observation window has length 192. The gain is compared only
on this window, avoiding any division by a lower density threshold. -/
theorem window {μ : Measure ℝ} [IsFiniteMeasure μ] (mass : μ.real Set.univ = 192)
    {p m q n : ℝ → ℝ}
    (ip : Integrable (fun y => gain (p y) (m y)) μ)
    (iq : Integrable (fun y => gain (q y) (n y)) μ)
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (hn : ∀ y, |n y| ≤ 77*q y)
    (test : ∀ᵐ y ∂μ, ∀ a : ℝ, |a| ≤ 77 →
      score (q y) (n y) a ≤ score (p y) (m y) a + nodeError) :
    (∫ y, gain (q y) (n y) ∂μ) ≤ (∫ y, gain (p y) (m y) ∂μ) + 192*nodeError := by
  have h := integral_mono_ae iq (ip.add (integrable_const nodeError))
    (test.mono fun y hy => transfer (hp y) (hq y) (hn y) hy)
  simp only [Pi.add_apply] at h
  rw [integral_add ip (integrable_const nodeError), integral_const, mass, smul_eq_mul] at h
  exact h

theorem price {B Bq G Gq Gw Gqw lattice outer aliasErr tail : ℝ}
    (base : B ≤ Bq + nodeError)
    (keep : Gw ≤ G) (windowBound : Gqw ≤ Gw + 192*nodeError)
    (discard : Gq ≤ Gqw + tail) (grid : lattice ≤ Gq + aliasErr)
    (value : Bq-lattice ≤ 0.166922310095540647682618268095949385256673596196106782326)
    (outside : outer ≤ 3.13448/10^55)
    (poisson : aliasErr ≤ 4.70/10^61) (omitted : tail ≤ 2.03/10^76) :
    B-G+outer < 0.166922310095540647682618268095949385256673596196106783 := by
  have h : nodeError ≤ 2.41/10^62 := by norm_num [nodeError]
  linarith

end Witsenhausen.Transfer
