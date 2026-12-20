module
public import Witsenhausen.GaussianLadder
@[expose] public section

open MeasureTheory Polynomial
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Ladder
open Effort (S endpoint)

/-! Source moments from scaled integer endpoints and a linear recurrence
with five terms corresponding to the shifted encoder quartic. -/

def base : ℕ → ℕ
  | 0 => 29455320736449341448289300256400000000
  | 1 => 1978058560369356892007235884160100000000
  | 2 => 26490404910299763285077920601600000000
  | 3 => 472403204178875033937586707709350000000
  | 4 => 1853767000325418973771750305132050000000
  | 5 => 639110362137611659314461476560100000000
  | _ => 1

def residualCoeff : ℕ → ℕ → ℤ
  | 0,0 => 1840957546028083840518081266025000000
  | 0,1 => -104640206694629559463676065716
  | 0,2 => -16281826882387740
  | 0,3 => 70175503980
  | 0,4 => -35
  | 1,0 => 442545086206183711283000004084699669065
  | 1,1 => -6710014695498014309415744393410
  | 1,2 => -2054923096206994462188
  | 1,3 => 2424548739640
  | 1,4 => 5670
  | 2,0 => 11483560703104722109948996800335997297
  | 2,1 => -80392058955879954278490325956
  | 2,2 => -36732454526503719858
  | 2,3 => -19658967700
  | 2,4 => 105
  | 3,0 => 281127803689462222913425578896092773516
  | 3,1 => -1251911546924757749012444405427
  | 3,2 => -544862032898523700950
  | 3,3 => -1183970783970
  | 3,4 => 2030
  | 4,0 => 1439981596622871820100150190369335335502
  | 4,1 => -4353505406127660386900588517974
  | 4,2 => -678677821958253700380
  | 4,3 => -8237767011150
  | 4,4 => 8785
  | 5,0 => 532433290805808299037068947779231881795
  | 5,1 => -1453430369121315989675994756286
  | 5,2 => 765719936953349495106
  | 5,3 => -4364413827100
  | 5,4 => 3360
  | _,_ => 0



def dS := 25*S^2

noncomputable def residual (i : ℕ) (x : ℝ) :=
  (shift (7+i):ℝ) - ev (x/S) (F (7+i))

theorem base_pos (i : ℕ) (hi : i < 7) : 0 < base i := by
  interval_cases i <;> norm_num [base]

set_option maxHeartbeats 5000000 in
theorem residual_eq (i : ℕ) (hi : i < 7) (x : ℝ) :
    residual i x =
      ∑ k ∈ Finset.range 5, (residualCoeff i k:ℝ)/base i*x^k := by
  unfold residual F
  rw [ite_eq_right (by omega : ¬ 7+i < 7),Row.eval_poly,ev_X]
  have he : which (7+i) = i := by unfold which; split <;> omega
  rw [he]
  interval_cases i <;>
    norm_num [Finset.sum_range_succ,residualCoeff,base,data,Row.branch,Encoder.Branch.value,
      Encoder.Branch.legendre,Encoder.Branch.coordinate,shift,center,which,S] <;> ring

def raw (i k : ℕ) := ladder dS (endpoint (i+1)) k - ladder dS (endpoint i) k

def layer (i : ℕ) : ℕ → Array ℤ
  | 0 => Array.ofFn fun k : Fin 245 => raw i k.val
  | l+1 =>
    let prev := layer i l
    Array.ofFn fun k : Fin (245-4*(l+1)) =>
      ∑ j ∈ Finset.range 5, residualCoeff i j * (prev[k.val+j]?.getD 0)

def entry (i l k : ℕ) := ((layer i l)[k]?).getD 0

noncomputable def weighted (i l k : ℕ) :=
  ∫ x in (endpoint i:ℝ)..(endpoint (i+1):ℝ), kernel dS x * residual i x^l * x^k

theorem weighted_zero (i k : ℕ) (hk : k ≤ 244) :
    weighted i 0 k = (raw i k:ℝ) / den dS 200 := by
  have hd : 0 < dS := by unfold dS S; positivity
  have hc := (kernel_continuous dS).mul (continuous_id.pow k)
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (endpoint i:ℝ) (μ := volume))
    (hc.intervalIntegrable _ (endpoint (i+1):ℝ))
  have he : moment dS (endpoint i) k + weighted i 0 k =
      moment dS (endpoint (i+1)) k := by
    simp only [moment,weighted,pow_zero,mul_one]
    exact h
  rw [ladder_eq _ _ _ hd hk,ladder_eq _ _ _ hd hk] at he
  rw [raw,Int.cast_sub,sub_div]
  exact eq_sub_of_add_eq' he

theorem weighted_step (i l k : ℕ) (hi : i < 7) :
    weighted i (l+1) k = ∑ j ∈ Finset.range 5,
      ((residualCoeff i j:ℝ)/base i)*weighted i l (k+j) := by
  have hr : Continuous (residual i) := by
    have he : residual i = fun x : ℝ => ∑ j ∈ Finset.range 5,
        (residualCoeff i j:ℝ)/base i*x^j := funext (residual_eq i hi)
    rw [he]
    exact continuous_finsetSum _ fun j _ => by fun_prop
  have he (x : ℝ) :
      kernel dS x * residual i x^(l+1)*x^k = ∑ j ∈ Finset.range 5,
        ((residualCoeff i j:ℝ)/base i)*(kernel dS x * residual i x^l*x^(k+j)) := by
    rw [pow_succ]
    calc
      _ = kernel dS x*residual i x^l*x^k *
          (∑ j ∈ Finset.range 5, (residualCoeff i j:ℝ)/base i*x^j) := by
            rw [← residual_eq i hi x]; ring
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  unfold weighted
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro j _
    have hc := kernel_continuous dS
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem weighted_entry (i l k : ℕ) (hi : i < 7) (hk : k+4*l ≤ 244) :
    weighted i l k = (entry i l k:ℝ) / ((base i:ℝ)^l * den dS 200) := by
  induction l generalizing k with
  | zero =>
    have ht : k < 245 := by omega
    have h : entry i 0 k = raw i k := by simp [entry,layer,ht]
    rw [h,pow_zero,one_mul,weighted_zero i k (by omega)]
  | succ l ih =>
    have ht : k < 245-4*(l+1) := by omega
    have he : entry i (l+1) k = ∑ j ∈ Finset.range 5,
        residualCoeff i j * entry i l (k+j) := by
      unfold entry
      rw [layer]
      simp [ht]
    rw [weighted_step i l k hi,he,Int.cast_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ih (k+j) (by omega),Int.cast_mul,pow_succ]
    ring

def sourceInteger (i l : ℕ) : ℚ :=
  (1/(S:ℚ)) * ((398942280401433/10^15/5) *
    ((entry i l 0:ℚ)/((base i:ℚ)^l * den dS 200)))

theorem sourceInteger_eq (i l : ℕ) (hi : i < 7) (hl : l < 62) :
    encoderMoment (7+i) l = sourceInteger i l := by
  apply Rat.cast_injective (α := ℝ)
  rw [encoderMoment,interval_eq,Effort.endpoint_eq i hi.le,Nat.add_assoc,
    Effort.endpoint_eq (i+1) (by omega),← intervalIntegral.inv_smul_integral_comp_div,
    smul_eq_mul]
  have h (x : ℝ) :
      ev (x/S) (sourcePoly*(C (shift (7+i))-F (7+i))^l) =
      (398942280401433/10^15/5:ℝ) * (kernel dS x * residual i x^l*x^0) := by
    rw [map_mul,map_pow,map_sub,ev_C,sourcePoly_eval,normalMajor]
    unfold residual kernel
    rw [show ((x/S)/5)^2/2 = x^2/(2*(dS:ℝ)) by
      unfold dS
      push_cast
      ring]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  change (S:ℝ)⁻¹ * (_ * weighted i l 0) = _
  rw [weighted_entry _ _ _ hi (by omega),sourceInteger]
  push_cast
  ring

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Ladder
