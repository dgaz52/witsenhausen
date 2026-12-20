module

public import Witsenhausen.EntryTransfer
public import Witsenhausen.Schedule
public import Witsenhausen.RadiusTransfer
public import Witsenhausen.MeshTransfer
public import Witsenhausen.OrderTransfer

@[expose] public section


namespace Witsenhausen.Numeric
open FiniteRule

private theorem mesh_size (x n : ℕ) :
    2*(x:ℝ)/(max 1 (2*x*2^n) : ℕ) ≤ ((1 / 2^n:ℚ):ℝ) := by
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast le_max_right (1:ℕ) (2*x*2^n)

set_option maxHeartbeats 130000 in
noncomputable def certified (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ)
    : Schedule k σ p := by
  let z := params k σ p
  let a := adaptiveStage k σ p
  have hcut := radius_transfer k σ hk hs p
  have hW : z.W = 3*z.T+2*z.R+z.B+1 := by simp only [z, params]
  have hS : z.S = z.T+z.R := by simp only [z, params]
  have hw : 0 < z.W := by rw [hW]; exact Nat.succ_pos _
  have hm : a.m = order z.H z.S z.W p := by simp only [a, adaptiveStage, z, params]
  have hl : a.l = digits z.H z.S z.W p a.m := by simp only [a, adaptiveStage, z, params]
  have hm' : a.m = z.m := by simp only [a, adaptiveStage, z]
  have hn : a.n = max 1 (2*z.R*2^(meshDepth k σ p z.H z.R z.T z.S z.W z.m)) := by
    simp only [a, adaptiveStage, z, params, Params.cells]
  have ht : a.t = max 1 (2*z.T*2^(meshDepth k σ p z.H z.R z.T z.S z.W z.m)) := by
    simp only [a, adaptiveStage, z, params, Params.actions]
  have ho := order_transfer z.H z.S z.W p hw
  have hB : z.B = BParam σ := params_B k σ p
  have hH : z.H = HParam σ := params_H k σ p
  refine {
    R := z.R
    T := z.T
    ρ := rho k σ p z.H z.R z.T z.S z.W z.m
    a := a
    hR := hcut.1
    hT := hcut.2.1
    hn := ?_
    hcut := fun _ _ => hcut.2.2.1
    tail := fun _ _ => hcut.2.2.2
    hm := ?_
    hl := ?_
    err := ?_
    hρ := ?_
    mesh := ?_
    hu := ?_
    ht := ?_
    mass := mass_transfer k σ hk hs p
    effort := effort_transfer k σ hk hs p
    noise := noise_transfer k σ hk hs p }
  · rw [hn]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  · rw [← hS, hm]; exact ho.1
  · rw [hl,hm]; exact ho.2.1
  · rw [← hB, ← hH, ← hS, ← hW, hl, hm]; exact ho.2.2
  · apply Rat.cast_pos.mpr; unfold rho; exact one_div_pos.mpr (pow_pos (by norm_num : (0:ℚ) < 2) _)
  · intro _ _
    rw [← hB, ← hH, ← hS, ← hW, hm']
    exact mesh_transfer k σ hk hs p z.H z.R z.T z.S z.W z.m
  · rw [hn]; unfold rho; exact mesh_size z.R (meshDepth k σ p z.H z.R z.T z.S z.W z.m)
  · rw [ht]; unfold rho; exact mesh_size z.T (meshDepth k σ p z.H z.R z.T z.S z.W z.m)

end Witsenhausen.Numeric



