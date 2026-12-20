module
public import Witsenhausen.SourceLadder
@[expose] public section

/-! A common source denominator and two shared tables. The first table
stores the ladder values for a single endpoint. The second retains the
zeroth component at every source order during a single sweep. -/
namespace Witsenhausen.UpperCertificate.RationalIntegration.Dense.Ladder
open Effort (S endpoint)

def sequence (d u : ℕ) (h : ℤ) : ℕ → Array ℤ
  | 0 => #[init d u 1 200,init d u 2 200]
  | k+1 =>
    let p := sequence d u h k
    let t := (d:ℤ)*((k+1)*(p[k]?.getD 0) - (u^(k+1):ℕ)*h) +
      ((L/(k+403) * u^(k+403):ℕ):ℤ)
    p.push t

theorem sequence_spec (d u : ℕ) (h : ℤ) (k : ℕ) :
    (sequence d u h k).size = k+2 ∧ ∀ j < k+2,
    (sequence d u h k)[j]?.getD 0 = extend d u h j := by
  induction k with
  | zero =>
    refine ⟨rfl,fun j hj => ?_⟩
    interval_cases j <;> rfl
  | succ k ih =>
    rw [sequence]
    refine ⟨by rw [Array.size_push,ih.1],fun j hj => ?_⟩
    rw [Array.getElem?_push,ih.1]
    split
    · rename_i he
      subst j
      simp only [Option.getD_some,ih.2 k (by omega)]
      rw [extend]
    · exact ih.2 j (by omega)

def endpointCache (u : ℕ) := sequence dS u (init dS u 0 200) 243

theorem endpointCache_spec (u k : ℕ) (hk : k < 245) :
    (endpointCache u)[k]?.getD 0 = ladder dS u k :=
  (sequence_spec _ _ _ 243).2 k hk

def starting (i : ℕ) :=
  let a := endpointCache (endpoint i)
  let b := endpointCache (endpoint (i+1))
  Array.ofFn fun k : Fin 245 => b[k.val]?.getD 0 - a[k.val]?.getD 0

theorem starting_eq (i : ℕ) : starting i = layer i 0 := by
  rw [layer]
  unfold starting
  dsimp only
  apply congrArg Array.ofFn
  funext k
  rw [endpointCache_spec _ _ k.isLt,endpointCache_spec _ _ k.isLt]
  rfl

def sweep (i : ℕ) : ℕ → Array ℤ × Array ℤ
  | 0 =>
    let a := starting i
    (a,#[a[0]?.getD 0])
  | l+1 =>
    let a := sweep i l
    let b := Array.ofFn fun k : Fin (245-4*(l+1)) =>
      ∑ j ∈ Finset.range 5, residualCoeff i j * (a.1[k.val+j]?.getD 0)
    (b,a.2.push (b[0]?.getD 0))

theorem sweep_spec (i l : ℕ) :
    (sweep i l).1 = layer i l ∧ (sweep i l).2.size = l+1 ∧
      ∀ j ≤ l, (sweep i l).2[j]?.getD 0 = entry i j 0 := by
  induction l with
  | zero =>
    rw [sweep]
    dsimp only
    rw [starting_eq]
    refine ⟨rfl,rfl,fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp [entry]
  | succ l ih =>
    rw [sweep]
    dsimp only
    rw [ih.1]
    refine ⟨by rw [layer],by rw [Array.size_push,ih.2.1],fun j hj => ?_⟩
    rw [Array.getElem?_push,ih.2.1]
    split
    · rename_i he
      subst j
      rw [entry,layer]
      rfl
    · exact ih.2.2 j (by omega)

def sourceNumerators (i : ℕ) :=
  let a := (sweep i 61).2
  fun l : ℕ => 398942280401433 * (a[l]?.getD 0) * ((base i:ℤ)^(61-l))

def sourceDen (i : ℕ) := S * 10^15 * 5 * (base i^61 * den dS 200)

private theorem normalize (x : ℚ) (s b d : ℚ) (hb : 0 < b) (l : ℕ) (hl : l ≤ 61) :
    1/s * (398942280401433/10^15/5 * (x/(b^l*d))) =
    (398942280401433*x*b^(61-l))/(s*10^15*5*(b^61*d)) := by
  rw [pow_sub₀ _ (ne_of_gt hb) hl]
  field_simp

theorem source_eq (i : ℕ) (hi : i < 7) (l : ℕ) (hl : l < 62) :
    encoderMoment (7+i) l = (sourceNumerators i l:ℚ) / sourceDen i := by
  rw [sourceInteger_eq i l hi hl,sourceInteger,sourceNumerators,sourceDen]
  dsimp only
  rw [(sweep_spec i 61).2.2 l (by omega)]
  push_cast
  exact normalize _ _ _ _ (by exact_mod_cast base_pos i hi) _ (by omega)

end Witsenhausen.UpperCertificate.RationalIntegration.Dense.Ladder
