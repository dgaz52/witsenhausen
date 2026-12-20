module
public import Witsenhausen.CodeTransfer
@[expose] public section

open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric
open RationalTables
namespace Named

def tol (p : ℕ) : ℚ := 1/2^(p+1)
def upper (f : ℚ → ℚ) (d : ℚ) := f (d/2) + d/2
def axis (f g a : ℚ → ℚ) (p : ℕ) := upper a (accuracy f g (tol p))
def test (l τ : ℚ) (p : ℕ) (s : ℕ → Bool) :=
  let t := adaptiveStage l τ (p+1)
  decide (score t.data (t.rect s) ≤ value t.data + 4*tol p)
def accepts (f g : ℚ → ℚ) (p : ℕ) (s : ℕ → Bool) :=
  test (axis f g f p) (axis f g g p) p s

theorem test_estimate {l τ : ℚ} (hl : 0 < l) (ht : 0 < τ) (p : ℕ) (s : ℕ → Bool) :
    let gap := M_val l τ (BParam τ) (HParam τ) (stringToCode s) - controlMinCost l τ
    (gap ≤ 2*(tol p:ℝ) → test l τ p s = true) ∧
    (test l τ p s = true → gap ≤ 6*(tol p:ℝ)) := by
  let _ : FiniteRule.Family := chosenFamily l τ hl ht
  have hl' := (Rat.cast_pos (K := ℝ)).mpr hl
  have ht' := (Rat.cast_pos (K := ℝ)).mpr ht
  have he := abs_le.mp (FiniteRule.tableScore_approx_M_val hl' ht' (p+1)
    (stringToCode_mem_codeCube s) (FiniteRule.inRect_stringToRect l τ (p+1) s))
  have hv := abs_le.mp (FiniteRule.vRat_approx_JStar hl' ht' (p+1) (by omega))
  have ht0 : (tol p:ℝ) = (2:ℝ)^(-((p+1:ℕ):ℤ)) := by
    rw [zpow_neg,zpow_natCast]; simp [tol]
  dsimp only [test]
  rw [← tables_eq l τ hl ht,decide_eq_true_eq,FiniteRule.scores,
    FiniteRule.values l τ (p+1) (by omega),← Rat.cast_le (K := ℝ),controlMinCost_eq_JStar]
  push_cast
  rw [show (FiniteRule.tables l τ (p+1)).rect s = FiniteRule.stringToRect l τ (p+1) s from rfl]
  unfold stageEta at he
  rw [← ht0] at he hv
  have hp : 0 < (tol p:ℝ) := by unfold tol; positivity
  constructor <;> intro h <;> linarith

theorem upper_spec {x : ℝ} {a : ℚ → ℚ} (hx : 0 < x) (ha : Names a x)
    {d : ℚ} (hd : 0 < d) (hu : d ≤ 1) :
    0 < upper a d ∧ x ≤ upper a d ∧ (upper a d:ℝ) - x ≤ d ∧
      (upper a d:ℝ) ≤ coarse a := by
  have h := abs_le.mp (ha (d/2) (by positivity))
  have h1 := (abs_le.mp (ha 1 (by norm_num))).1
  have h2 := le_abs_self ((a 1):ℝ)
  have h3 : (d:ℝ) ≤ 1 := by exact_mod_cast hu
  rw [← Rat.cast_pos (K := ℝ)]
  unfold upper coarse
  push_cast at *
  exact ⟨by linarith [h.1],by linarith [h.1],by linarith [h.2],by linarith [h.2]⟩

structure Window (k σ : ℝ) (l τ : ℚ) (p : ℕ) : Prop where
  posL : 0 < l
  posT : 0 < τ
  lower : σ ≤ τ
  upper : (τ:ℝ) ≤ σ+1
  bound : k ≤ l
  diff : |controlMinCost l τ - controlMinCost k σ| ≤ tol p
  forward : ∀ c ∈ CodeCube, M_val k σ (BParam τ) (HParam τ) c = controlMinCost k σ →
    M_val l τ (BParam τ) (HParam τ) c ≤ controlMinCost k σ + tol p
  backward : ∀ c ∈ CodeCube, M_val l τ (BParam τ) (HParam τ) c ≤ controlMinCost l τ + l →
    M_val k σ (BParam τ) (HParam τ) c ≤ M_val l τ (BParam τ) (HParam τ) c + tol p

theorem window {k σ : ℝ} {f g : ℚ → ℚ} (hk : 0 < k) (hs : 0 < σ)
    (hf : Names f k) (hg : Names g σ) (p : ℕ) :
    Window k σ (axis f g f p) (axis f g g p) p := by
  let d := accuracy f g (tol p)
  have hK := coarse_pos f
  have hS := coarse_pos g
  have hd : 0 < d := by unfold d accuracy tol; exact lt_min (by norm_num) (by positivity)
  have hu : d ≤ 1 := min_le_left _ _
  have hr : (d:ℝ) ≤ 1 := by exact_mod_cast hu
  have hb : (d:ℝ) * (1+2*modulus (coarse f) (coarse g)) ≤ tol p := by
    unfold modulus
    exact_mod_cast (le_div_iff₀ (by positivity : (0:ℚ) <
      1+2*((1+coarse f)*((coarse g)^2+1)+2*coarse f))).mp
      (show d ≤ _ from min_le_right _ _)
  have hn : 0 ≤ (d:ℝ)*modulus (coarse f) (coarse g) := by unfold modulus; positivity
  have hsmall : (d:ℝ)*modulus (coarse f) (coarse g) ≤ tol p := by
    linarith [(Rat.cast_pos (K := ℝ)).mpr hd]
  obtain ⟨hl,hkl,hld,hlK⟩ := upper_spec hk hf hd hu
  obtain ⟨ht,hst,htd,htS⟩ := upper_spec hs hg hd hu
  have hl' := hk.trans_le hkl
  have ht' := hs.trans_le hst
  have h1 : |σ-(upper g d:ℝ)| ≤ d := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]; exact htd
  have h2 : |(upper g d:ℝ)-σ| ≤ d := by rwa [abs_sub_comm]
  have h3 : k-(upper f d:ℝ) ≤ d := by linarith [(Rat.cast_pos (K := ℝ)).mpr hd]
  have h4 := hst.trans htS
  have h5 := hkl.trans hlK
  unfold axis
  refine ⟨hl,ht,hst,by change (upper g d:ℝ) ≤ _; linarith,hkl,?_,?_,?_⟩
  · have ha := value_transfer hk hl' hs ht' h4 hlK h1 hr hld
    have hh := value_transfer hl' hk ht' hs htS h5 h2 hr h3
    exact abs_le.mpr ⟨by linarith only [hh,hsmall],by linarith only [ha,hsmall]⟩
  · intro c hc he
    have h := code_transfer hk hl' hs ht' h4 hlK h1 hr hld
      (BParam_nonneg _) hc (he.le.trans (le_add_of_nonneg_right hk.le))
    rw [he] at h
    exact h.trans (add_le_add le_rfl hsmall)
  · intro c hc he
    exact (code_transfer hl' hk ht' hs htS h5 h2 hr h3
      (BParam_nonneg _) hc he).trans (add_le_add le_rfl hsmall)

end Named
end Witsenhausen.Numeric
