module
public import Witsenhausen.TripleBatch
@[expose] public section

namespace Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Triples
open DP Batch

noncomputable def cost (k i g t code : ℕ) :=
  if 2 ≤ i ∧ i < 19 ∧ t ≤ 720 ∧ g ≤ 720 then
    (if g ≤ 27 then piece k (i-2) (i-1) i g t (code%65536) else 0) +
    (if t ≤ 27 then piece k i (i-1) (i-2) t g (code/65536) else 0)
  else 0

theorem cost_le {k : ℕ} (hk : k ≤ 40) (i g t code : ℕ) :
    cost k i g t code ≤ triple (nodeData k) i g t := by
  unfold cost
  split
  · rename_i h
    have hi := h.2.1
    rw [triple,ite_eq_left (by omega : 2 ≤ i ∧ (t:ℤ) ≤ 720 ∧ (g:ℤ) ≤ 720)]
    simp only [Int.toNat_natCast]
    apply Nat.add_le_add
    · split
      · rw [ite_eq_left (by omega : (g:ℤ) ≤ 140)]
        exact piece_le hk (by omega) (by omega) hi _ _ _
      · exact Nat.zero_le _
    · split
      · rw [ite_eq_left (by omega : (t:ℤ) ≤ 140)]
        exact piece_le hk hi (by omega) (by omega) _ _ _
      · exact Nat.zero_le _
  · exact Nat.zero_le _

def Valid (k i g v : ℕ) : Prop :=
  ∀ l < 269, lane l v < 2^61 ∧ lane l v ≤ triple (nodeData k) i g (gap l)

noncomputable def validate (k i g v codes : ℕ) :=
  batch (fun l =>
    let x := Tri.atWord l v
    Nat.beq x 0 || (Nat.ble x (2^61-1) &&
      Nat.ble x (cost k i g (gap l).toNat (Tri.atWord l codes)))) 269

theorem validate_sound {k i g v codes : ℕ} (hk : k ≤ 40) (h : validate k i g v codes = true) :
    Valid k i g v := by
  intro l hl
  have e := batch_spec h hl
  simp only [Tri.atWord_eq,Bool.or_eq_true,Bool.and_eq_true] at e
  have hh : 0 ≤ gap l := by unfold gap; split_ifs <;> omega
  rcases e with e|⟨e,f⟩
  · rw [Nat.eq_of_beq_eq_true e]
    exact ⟨by decide,Nat.zero_le _⟩
  have t := (Nat.le_of_ble_eq_true f).trans (cost_le hk _ _ _ _)
  rw [Int.toNat_of_nonneg hh] at t
  have := Nat.le_of_ble_eq_true e
  exact ⟨by omega,t⟩

def repeatBlock (v start : ℕ) :=
  ((v % 2^(64*229)) / 2^(64*28)) <<< (64*start)

theorem repeated (v start l : ℕ) : lane l (repeatBlock v start) =
    if start ≤ l ∧ l < start+201 then lane (28+(l-start)) v else 0 := by
  rw [repeatBlock,lane_up]
  split
  · rw [ite_eq_right (by omega : ¬(start ≤ l ∧ l < start+201))]
  rw [← Nat.shiftRight_eq_div_pow]
  change lane (l-start) (cut _ 28) = _
  rw [lane_cut]
  split
  · exact Raw.low_lane (by omega) _
  · exact lane_low_zero (by omega) _

def inflate (v : ℕ) :=
  v % 2^(64*269) ||| repeatBlock v 269 ||| repeatBlock v 470 |||
    repeatBlock v 671 ||| repeatBlock v 872

theorem inflate_ok {k j g v : ℕ} (hv : Valid k (j+2) g v) :
    Raw.tripleOk (nodeData k) j g (inflate v) := by
  intro l hl
  have h (r : ℕ) (hr : r < 269) (he : gap r = gap l) :
      lane r v < 2^61 ∧ lane r v ≤ triple (nodeData k) (j+2) g (gap l) := he ▸ hv r hr
  simp only [inflate,lane_lor,repeated]
  by_cases e : l < 269
  · rw [Raw.low_lane e]
    simp only [ite_eq_right (by omega : ¬(269 ≤ l ∧ l < 269+201)),
      ite_eq_right (by omega : ¬(470 ≤ l ∧ l < 470+201)),
      ite_eq_right (by omega : ¬(671 ≤ l ∧ l < 671+201)),
      ite_eq_right (by omega : ¬(872 ≤ l ∧ l < 872+201)),Nat.or_zero]
    exact hv _ e
  rw [lane_low_zero (by omega : 269 ≤ l)]
  split_ifs <;> simp only [Nat.or_zero,Nat.zero_or] <;> first | omega | apply h _ (by omega); unfold gap; split_ifs <;> omega

end Witsenhausen.ChainCertificate.Rational.Fixed.Small.Potential.Triples
