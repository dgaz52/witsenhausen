module
public import Witsenhausen.BinForm
@[expose] public section

open MeasureTheory Polynomial
namespace Witsenhausen.UpperCertificate.RationalIntegration

/-! Centered source moments using rational lists in ascending order.
The argument of the Gaussian polynomial is quadratic, and advancing
the moment order multiplies a list by a quartic. -/

namespace Dense

noncomputable def value (t : ℝ) : List ℚ → ℝ
  | [] => 0
  | q::p => q + t*value t p

def add : List ℚ → List ℚ → List ℚ
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q

def scale (a : ℚ) (p : List ℚ) := p.map (a*·)

def mul (q : List ℚ) : List ℚ → List ℚ
  | [] => []
  | a::p => add (scale a q) (0::mul q p)

theorem value_add (t : ℝ) (p q : List ℚ) :
    value t (add p q) = value t p + value t q := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons a p ih =>
    cases q <;> simp [add,value,ih]; ring

theorem value_scale (t : ℝ) (a : ℚ) (p : List ℚ) :
    value t (scale a p) = a*value t p := by
  induction p with
  | nil => simp [scale,value]
  | cons b p ih =>
    unfold scale at *
    simp [value,ih]
    ring

theorem value_mul (t : ℝ) (p q : List ℚ) :
    value t (mul p q) = value t p * value t q := by
  induction q with
  | nil => simp [mul,value]
  | cons a q ih =>
    rw [mul,value_add,value_scale,value,value,ih]
    push_cast
    ring

theorem continuous_value (p : List ℚ) : Continuous (fun t => value t p) := by
  induction p with
  | nil => simp only [value]; exact continuous_const
  | cons a p ih =>
    simp only [value]
    exact continuous_const.add (continuous_id.mul ih)

def integralAt : List ℚ → ℕ → ℚ
  | [],_ => 0
  | q::p,m => q*powerBand (-1) 1 m + integralAt p (m+1)

theorem integralAt_eq (p : List ℚ) (m : ℕ) :
    (∫ t in (-1:ℝ)..1, value t p * t^m) = (integralAt p m : ℝ) := by
  induction p generalizing m with
  | nil => simp [integralAt,value]
  | cons q p ih =>
    have h (t : ℝ) : value t (q::p) * t^m = q*t^m + value t p*t^(m+1) := by
      rw [value,pow_succ]
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,ih,
      integralAt,powerBand]
    · push_cast; rfl
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact ((continuous_value p).mul (continuous_id.pow _)).intervalIntegrable _ _

def gaussPair (v : List ℚ) : ℕ → List ℚ × List ℚ
  | 0 => ([1],[])
  | n+1 =>
    let a := gaussPair v n
    (mul a.1 v,add a.2 (scale (1/n.factorial) a.1))

theorem gaussPair_eq (v : List ℚ) (t : ℝ) (n : ℕ) :
    value t (gaussPair v n).1 = (value t v)^n ∧
    value t (gaussPair v n).2 = ∑ i ∈ Finset.range n, (value t v)^i / (i.factorial:ℝ) := by
  induction n with
  | zero => simp [gaussPair,value]
  | succ n ih =>
    rw [gaussPair]
    dsimp only
    rw [value_mul,value_add,value_scale,ih.1,ih.2,pow_succ,Finset.sum_range_succ]
    push_cast
    exact ⟨rfl,by ring⟩

def source (u : List ℚ) :=
  scale (398942280401433/10^15/5) (gaussPair (scale (-1/50) (mul u u)) 201).2

theorem source_eq (u : List ℚ) (t : ℝ) : value t (source u) = ev (value t u) sourcePoly := by
  rw [source,value_scale,(gaussPair_eq _ _ _).2,value_scale,value_mul,sourcePoly_eval]
  unfold normalMajor expSum
  push_cast
  rw [show -1/(50:ℝ)*(value t u*value t u) = -((value t u/5)^2/2) by ring]
  ring

def middle (i : ℕ) : ℚ := (edge i + edge (i+1))/2
def radius (i : ℕ) : ℚ := (edge (i+1) - edge i)/2
def input (i : ℕ) := [middle i, radius i]

def legendre (R : Row) (w : List ℚ) :=
  let z := scale ((R.hi-R.lo)⁻¹) (add (scale 2 w) [-(R.lo+R.hi)])
  let e := [35*R.e]
  let d := add [20*R.d] (mul e z)
  let c := add [12*R.c-30*R.e] (mul d z)
  let b := add [8*R.b-12*R.d] (mul c z)
  scale (1/800000000) (add [8*R.a-4*R.c+3*R.e] (mul b z))

theorem legendre_eq (R : Row) (w : List ℚ) (t : ℝ) :
    value t (legendre R w) = R.branch.value (value t w) := by
  unfold legendre Encoder.Branch.value Encoder.Branch.legendre Encoder.Branch.coordinate Row.branch
  dsimp only
  simp only [value_add,value_mul,value_scale,value,mul_zero,add_zero]
  push_cast
  rw [show ((R.hi:ℝ)-R.lo)⁻¹*(2*value t w + -((R.lo:ℝ)+R.hi)) =
    (2*value t w-R.lo-R.hi)/((R.hi:ℝ)-R.lo) by ring]
  generalize (2*value t w-R.lo-R.hi)/((R.hi:ℝ)-R.lo) = u
  ring

def state (i : ℕ) :=
  if i < 7 then scale (-1) (legendre (data (which i)) (scale (-1) (input i)))
  else legendre (data (which i)) (input i)

theorem state_eq (i : ℕ) (t : ℝ) :
    value t (state i) = ev (value t (input i)) (F i) := by
  unfold state F
  split <;> simp only [value_scale,legendre_eq,map_neg,Row.eval_poly,ev_X,
    Rat.cast_neg,Rat.cast_one,neg_one_mul]

theorem centered (i : ℕ) (p : List ℚ) (P : ℚ[X])
    (h : ∀ t, value t p = ev (value t (input i)) P) :
    interval P (edge i) (edge (i+1)) = radius i * integralAt p 0 := by
  apply Rat.cast_injective (α := ℝ)
  rw [interval_eq,Rat.cast_mul,← integralAt_eq]
  have h' := intervalIntegral.smul_integral_comp_mul_add
    (a := (-1:ℝ)) (b := 1) (fun x => ev x P) (radius i:ℝ) (middle i:ℝ)
  rw [smul_eq_mul,show (radius i:ℝ)*(-1)+middle i = edge i by
    unfold radius middle; push_cast; ring,
    show (radius i:ℝ)*1+middle i = edge (i+1) by
      unfold radius middle; push_cast; ring] at h'
  rw [← h']
  have hu (t : ℝ) : value t (input i) = (radius i:ℝ)*t+middle i := by
    simp only [input,value]; ring
  simp_rw [h,hu,pow_zero,mul_one]

def firstCost (i : ℕ) :=
  let error := add (state i) (scale (-1) (input i))
  let p := mul (source (input i)) (scale (1/25) (mul error error))
  radius i * integralAt p 0

theorem firstCell_eq (i : ℕ) : firstCell i = firstCost i := by
  unfold firstCell firstCost
  apply centered
  intro t
  simp only [value_mul,value_scale,value_add,source_eq,state_eq,firstPoly_eval]
  push_cast
  ring

def momentRows (p z : List ℚ) : ℕ → List ℚ
  | 0 => []
  | n+1 => integralAt p 0 :: momentRows (mul p z) z n

theorem momentRows_spec (i : ℕ) (p z : List ℚ) (P : ℚ[X])
    (hp : ∀ t, value t p = ev (value t (input i)) P)
    (hz : ∀ t, value t z = ev (value t (input i)) (C (shift i) - F i))
    (l n : ℕ) (hl : l < n) :
    interval (P * (C (shift i) - F i)^l) (edge i) (edge (i+1)) =
      radius i * ((momentRows p z n)[l]?.getD 0) := by
  induction l generalizing n p P with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_zero,mul_one,momentRows]
      exact centered i p P hp
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ',← mul_assoc,momentRows]
      exact ih (mul p z) (P * (C (shift i) - F i))
        (fun t => by rw [value_mul,hp,hz,map_mul]) n (by omega)

def sourceTable (i : ℕ) : Array ℚ :=
  let z := add [center i/16] (scale (-1) (state i))
  (momentRows (source (input i)) z 403).toArray

def readSource (i : ℕ) (a : Array ℚ) (l : ℕ) := radius i * (a[l]?.getD 0)

theorem encoderMoment_eq (i l : ℕ) (hl : l ≤ 402) :
    encoderMoment i l = readSource i (sourceTable i) l := by
  unfold encoderMoment readSource sourceTable
  dsimp only
  rw [List.getElem?_toArray]
  apply momentRows_spec _ _ _ _ (source_eq _) _ _ _ (by omega)
  intro t
  simp only [value_add,value_scale,value,mul_zero,add_zero,state_eq,map_sub,ev_C,shift]
  push_cast
  ring

theorem mix_source (i : ℕ) (D : ℕ → ℕ → ℚ) :
    mix (encoderMoment i) D = mix (readSource i (sourceTable i)) D := by
  unfold mix
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hn hl
  rw [encoderMoment_eq i (l+2) (by omega),encoderMoment_eq i (l+1) (by omega),
    encoderMoment_eq i l (by omega)]

def decoderTable (i : ℕ) : Array (Array ℚ) :=
  Array.ofFn fun r : Fin 3 => Array.ofFn fun m : Fin 401 => closedDecoder i r.val m.val

def readDecoder (a : Array (Array ℚ)) (r m : ℕ) : ℚ :=
  ((a[r]?.getD #[])[m]?).getD 0

theorem readDecoder_eq (i r m : ℕ) (hr : r < 3) (hm : m < 401) :
    readDecoder (decoderTable i) r m = closedDecoder i r m := by
  simp [readDecoder,decoderTable,hr,hm]

def secondCost (i : ℕ) : ℚ :=
  let E := sourceTable i
  let D := decoderTable i
  mix (readSource i E) (readDecoder D)

theorem secondCost_eq (i : ℕ) :
    mix (encoderMoment i) (decoderMoment i) = secondCost i := by
  rw [mix_closed,mix_source]
  unfold secondCost mix
  dsimp only
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mem_range] at hn
  rw [readDecoder_eq i 0 _ (by decide) (by omega),readDecoder_eq i 1 _ (by decide) (by omega),
    readDecoder_eq i 2 _ (by decide) (by omega)]

def bound : ℚ :=
  (∑ i ∈ Finset.range 14, (firstCost i + secondCost i)) + 4/10^12

theorem bound_eq : total = bound := by
  rw [total_separated]
  unfold separatedTotal firstTotal bound
  rw [Finset.sum_add_distrib]
  simp_rw [firstCell_eq,secondCost_eq]

theorem arithmetic_upper : controlMinCost (1/25) 5 ≤ (bound:ℝ) :=
  bound_eq ▸ rational_upper

end Dense
end Witsenhausen.UpperCertificate.RationalIntegration
