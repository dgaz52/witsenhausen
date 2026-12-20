module

public import Witsenhausen.SetupCost

@[expose] public section

/-!
# Prefix horizons and rectangle extraction

Monotonicity of the pairing function reduces the rectangular maximum
to one corner. The extractor uses shift-and-add multiplication for paired
addresses and scans the prefix from its least significant digit. Each
coordinate is accumulated from left to right. Scan lengths are padded to
one width shared by the stages up to the target precision.
-/
namespace Witsenhausen.Numeric.PrefixCost
open Bits RationalTables

def edge (m l : ℕ) := if l = 0 then 0 else Nat.pair m (l-1)

theorem edge_eq (m l : ℕ) :
    edge m l = (Finset.range (m+1)).sup (fun j =>
      (Finset.range l).sup fun r => Nat.pair j r) := by
  by_cases h : l = 0
  · simp [edge,h]
    exact le_antisymm (Nat.zero_le _) (Finset.sup_le fun _ _ => le_rfl)
  rw [edge,ite_eq_right h]
  apply le_antisymm
  · exact (Finset.le_sup (f:=Nat.pair m) (Finset.mem_range.mpr
      (show l-1 < l by omega))).trans (Finset.le_sup
        (f:=fun j => (Finset.range l).sup (Nat.pair j))
        (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  · refine Finset.sup_le fun j hj => Finset.sup_le fun r hr => ?_
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hr' := Finset.mem_range.mp hr
    have hm : Monotone fun a => Nat.pair a r :=
      StrictMono.monotone (fun _ _ ha => Nat.pair_lt_pair_left r ha)
    have hl : Monotone (Nat.pair m) :=
      StrictMono.monotone (fun _ _ ha => Nat.pair_lt_pair_right m ha)
    exact (hm hj').trans (hl (show r ≤ l-1 by omega))

def address (w i j : ℕ) :=
  if cmp w j i then school w i i + i + j else school w j j + i

theorem address_eq {w i j : ℕ} (hi : i < w) (hj : j < w) :
    address w i j = Nat.pair i j := by
  have hi' := hi.trans (Nat.lt_two_pow_self (n:=w))
  have hj' := hj.trans (Nat.lt_two_pow_self (n:=w))
  simp only [address, Nat.pair, cmp_spec _ _ _ hj' hi',
    school_eq _ _ _ hi', school_eq _ _ _ hj']
  split_ifs <;> omega

def shiftBit (w : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, k => (decide (k%2 = 1),scanCost w)
  | d+1, k =>
    let b := shiftBit w d (k/2)
    (b.1,b.2+scanCost w)

theorem shiftBit_eq (w d k : ℕ) :
    shiftBit w d k = (Nat.testBit k d,(d+1)*scanCost w) := by
  induction d generalizing k with
  | zero => simp [shiftBit]
  | succ d ih =>
    simp only [shiftBit,ih,Nat.testBit_succ]
    rw [Nat.succ_mul (d+1)]

def digit (w L k j r : ℕ) :=
  let i := address w j r
  let u := shiftBit w (L-1-i) k
  (if i < L then u.1 else false, u.2 + schoolCost w + 8*scanCost w)

def bitPrice (w : ℕ) := schoolCost w + (w+9)*scanCost w

theorem digit_spec {w L j r : ℕ} (k : ℕ) (hL : L ≤ w) (hj : j < w) (hr : r < w) :
    (digit w L k j r).1 = bitAt (natToBits L k) j r ∧
    (digit w L k j r).2 ≤ bitPrice w := by
  simp only [digit,address_eq hj hr,shiftBit_eq,bitAt,natToBits,bitPrice]
  refine ⟨trivial,?_⟩
  have h := Nat.mul_le_mul_right (scanCost w) (show L-1-Nat.pair j r+1 ≤ w+1 by omega)
  rw [add_mul w 9, add_mul w 1] at *
  omega

def coordinate (w L k j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | r+1 =>
    let a := coordinate w L k j r
    let b := digit w L k j r
    (2*a.1 + if b.1 then 1 else 0, a.2 + b.2)

theorem coordinate_spec {w L j l : ℕ} (k : ℕ) (hL : L ≤ w) (hj : j < w) (hl : l ≤ w) :
    (coordinate w L k j l).1 = prefixVal l (bitAt (natToBits L k) j) ∧
    (coordinate w L k j l).2 ≤ l*bitPrice w := by
  induction l with
  | zero => simp [coordinate,prefixVal_zero]
  | succ l ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hc,hd⟩ := digit_spec k hL hj (show l < w by omega)
    simp only [coordinate,ha,hc,prefixVal_succ,Nat.succ_mul]
    exact ⟨trivial,Nat.add_le_add hb hd⟩

def dims (a : ℕ → Stage) (q : ℕ) := max ((a q).m+1) (a q).l

def extent (a : ℕ → Stage) (p : ℕ) := maxH (dims a) p + (p+1)
def width (a : ℕ → Stage) (p : ℕ) := (extent a p)^2

theorem size_spec (a : ℕ → Stage) (p : ℕ) {q : ℕ} (hq : q ≤ p) :
    (a q).m+1 ≤ width a p ∧ (a q).l ≤ width a p ∧ maxH (horizon a) p ≤ width a p := by
  have he (i : ℕ) (hi : i ≤ p) : dims a i ≤ extent a p :=
    (le_maxH _ hi).trans (Nat.le_add_right _ _)
  have hs : extent a p ≤ width a p := Nat.le_self_pow (by decide) _
  have hd := (he q hq).trans hs
  unfold dims at hd
  refine ⟨(max_le_iff.mp hd).1,(max_le_iff.mp hd).2,Finset.sup_le ?_⟩
  intro i hi
  have h := he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  unfold dims at h
  unfold horizon
  split
  · exact Nat.zero_le _
  · rw [← edge_eq]
    unfold edge
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · refine (Nat.pair_lt_max_add_one_sq _ _).trans_le ?_
      exact Nat.pow_le_pow_left (by omega) _


def peak (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | q+1 =>
    let z := peak w f q
    (max z.1 (f q),z.2+bitPrice w)

theorem peak_eq (w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    peak w f n = ((Finset.range n).sup f,n*bitPrice w) := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    simp only [peak,ih,Nat.succ_mul,Finset.range_add_one,Finset.sup_insert,
      max_comm]

def height (a : ℕ → Stage) (w q : ℕ) :=
  if q=0 then 0 else
    (if (a q).l=0 then 0 else address w (a q).m ((a q).l-1)) + 1

theorem height_eq (a : ℕ → Stage) (p : ℕ) {q : ℕ} (hq : q ≤ p) :
    height a (width a p) q = horizon a q := by
  obtain ⟨hm,hl,_⟩ := size_spec a p hq
  unfold height horizon
  rw [← edge_eq, address_eq (show (a q).m < width a p by omega)
    (show (a q).l-1 < width a p by omega)]
  rfl

def setup (a : ℕ → Stage) (p : ℕ) :=
  let e := peak 0 (dims a) (p+1)
  let w := (e.1+(p+1))^2
  let h := peak w (height a w) (p+1)
  (w,h.1,h.2 + (p+2)*bitPrice w)

theorem setup_eq (a : ℕ → Stage) (p : ℕ) :
    setup a p = (width a p,maxH (horizon a) p,(2*p+3)*bitPrice (width a p)) := by
  have he : (Finset.range (p+1)).sup (height a (width a p)) = maxH (horizon a) p :=
    Finset.sup_congr rfl fun i hi => height_eq a p (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simp only [setup,peak_eq]
  change (width a p,(Finset.range (p+1)).sup (height a (width a p)),
    (p+1)*bitPrice (width a p)+(p+2)*bitPrice (width a p)) = _
  rw [he,← add_mul,show p+1+(p+2)=2*p+3 by omega]

def extract (a : ℕ → Stage) (p q k : ℕ) : RectIdx (a q).m (a q).l × ℕ :=
  let w := (setup a p).1
  let L := (setup a p).2.1
  let x := fun i : Fin ((a q).m+1) => coordinate w L k i.val (a q).l
  (fun i => ⟨(x i).1 % 2^(a q).l, Nat.mod_lt _ (by positivity)⟩, ∑ i, (x i).2)

theorem extract_spec (a : ℕ → Stage) (p q k : ℕ) (hq : q ≤ p) :
    let w := width a p
    (extract a p q k).1 = (a q).rect (natToBits (maxH (horizon a) p) k) ∧
    (extract a p q k).2 ≤ w*(w*bitPrice w) := by
  intro w
  obtain ⟨hm,hl,hL⟩ := size_spec a p hq
  have h (i : Fin ((a q).m+1)) := coordinate_spec k hL (i.isLt.trans_le hm) hl
  simp only [extract,setup_eq]
  constructor
  · funext i
    apply Fin.ext
    dsimp only [Stage.rect]
    rw [(h i).1, Nat.mod_eq_of_lt (prefixVal_lt _ _)]
  · calc
      _ ≤ ∑ _i : Fin ((a q).m+1), w*bitPrice w := Finset.sum_le_sum fun i _ =>
        (h i).2.trans (Nat.mul_le_mul_right _ hl)
      _ = ((a q).m+1)*(w*bitPrice w) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hm

theorem width_le (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ D : ℕ, ∀ p, width (adaptiveStage k σ) p ≤ D*(p+1)^2 := by
  obtain ⟨C,hC⟩ := indices_linear k σ hk hs
  refine ⟨(C+1)^2, fun p => ?_⟩
  have h : maxH (dims (adaptiveStage k σ)) p ≤ C*(p+1) := by
    refine Finset.sup_le fun q hq => ?_
    have hq' : q+1 ≤ p+1 := Finset.mem_range.mp hq
    exact (max_le (hC q).1 (hC q).2).trans (Nat.mul_le_mul_left _ hq')
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by unfold extent; rw [add_mul C 1,one_mul]; omega) _


/-- The fee pads every rectangle to w coordinates of w bits each,
with two further slots for the prefix counter and control decisions. -/
def fee (w : ℕ) := w*(w*bitPrice w) + 2*bitPrice w

def test (k σ : ℚ) (p i q : ℕ) :=
  let a := adaptiveStage k σ
  let r := extract a p q i
  let b := SearchExecution.probe k σ q r.1
  (if q=0 then true else b.1, b.2 + r.2)

theorem test_spec (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p i q : ℕ) (hq : q ≤ p) :
    let a := adaptiveStage k σ
    let L := maxH (horizon a) p
    (test k σ p i q).1 = integerTest k σ q (natToBits L i) ∧
    (test k σ p i q).2 ≤ SearchExecution.visitPrice k σ q + fee (width a p) := by
  intro a L
  obtain ⟨he,hb⟩ := extract_spec a p q i hq
  dsimp only [test]
  constructor
  · rw [he]
    exact congrArg Prod.fst (SearchExecution.test_eq k σ hk hs q (natToBits L i))
  · exact Nat.add_le_add (SearchExecution.probe_price k σ q _).le
      (hb.trans (Nat.le_add_right _ _))

def visit (k σ : ℚ) (p i : ℕ) :=
  let w := (setup (adaptiveStage k σ) p).1
  ((List.range (p+1)).all (fun q => (test k σ p i q).1),
    SearchExecution.costPerVisit k σ p + (p+1)*fee w)

theorem visit_covers (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p i : ℕ) :
    ((List.range (p+1)).map fun q => (test k σ p i q).2).sum ≤ (visit k σ p i).2 := by
  let w := width (adaptiveStage k σ) p
  have h (l : List ℕ) (hl : ∀ q ∈ l, q ≤ p) :
      (l.map fun q => (test k σ p i q).2).sum ≤
      (l.map (SearchExecution.visitPrice k σ)).sum + l.length * fee w := by
    induction l with
    | nil => simp
    | cons q l ih =>
      have ha := (test_spec k σ hk hs p i q (hl q (by simp))).2
      have hb := ih fun j hj => hl j (by simp [hj])
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      unfold w at *
      omega
  simp only [visit,setup_eq,SearchExecution.costPerVisit]
  simpa only [List.length_range,w] using h (List.range (p+1)) fun q hq =>
    Nat.le_of_lt_succ (List.mem_range.mp hq)

def route (k σ : ℚ) (p : ℕ) :=
  let L := (setup (adaptiveStage k σ) p).2.1
  SearchExecution.scan (visit k σ p) 0 (2^L)

theorem route_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let a := adaptiveStage k σ
    let L := maxH (horizon a) p
    let z := Search.search L p (integerTest k σ)
    route k σ p = (z.1,z.2*(SearchExecution.costPerVisit k σ p + (p+1)*fee (width a p))) := by
  intro a L z
  let f := fun i => (List.range (p+1)).all (fun q => integerTest k σ q (natToBits L i))
  have he (i : ℕ) : visit k σ p i =
      (f i,SearchExecution.costPerVisit k σ p + (p+1)*fee (width a p)) := by
    simp only [visit,setup_eq,f]
    apply Prod.ext
    · apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact forall_congr' fun q => forall_congr' fun hq =>
        iff_of_eq (congrArg (· = true)
          (test_spec k σ hk hs p i q (Nat.le_of_lt_succ (List.mem_range.mp hq))).1)
    · rfl
  simp only [route,setup_eq,funext he]
  exact SearchExecution.scan_eq f _ _ _

def execute (k σ : ℚ) (p : ℕ) :=
  let a := adaptiveStage k σ
  let u := setup a p
  let s := route k σ p
  let i := if s.1 < 2^u.2.1 then s.1 else 0
  let r := extract a p p i
  let b := SearchExecution.emit k σ p r.1
  let degrees := ∑ q ∈ Finset.range (p+1), (SetupCost.setup (params k σ q)).2
  (b.1, s.2 + b.2 + degrees + u.2.2 + fee u.1)

theorem execute_eq (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let w := width (adaptiveStage k σ) p
    let c := SetupCost.charged k σ p
    execute k σ p = (c.1, c.2 + ((2*p+3)*bitPrice w +
      ((counted k σ p).2*(p+1)*fee w + fee w))) := by
  intro w c
  simp only [execute,setup_eq,route_eq k σ hk hs p,c,SetupCost.charged,
    SearchExecution.execute,SearchExecution.route_eq k σ hk hs p,counted]
  rw [(extract_spec (adaptiveStage k σ) p p _ le_rfl).1]
  apply Prod.ext
  · rfl
  · dsimp only [w]
    rw [mul_add,← mul_assoc]
    ring

theorem width_pos (a : ℕ → Stage) (p : ℕ) : p+1 ≤ width a p :=
  (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) (extent a p))

theorem bitPrice_bound (w : ℕ) (hw : 0 < w) : bitPrice w ≤ 128*w^2 := by
  simp only [bitPrice,schoolCost,scanCost,repeatCost_eq]
  nlinarith

theorem fee_bound (w : ℕ) (hw : 0 < w) : fee w ≤ 512*w^4 := by
  have h := bitPrice_bound w hw
  calc
    _ ≤ w*(w*(128*w^2)) + 2*(128*w^2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.mul_le_mul_left _ h)
    _ ≤ _ := by linarith only [Nat.pow_le_pow_right hw (by decide : 2 ≤ 4),Nat.zero_le (w^4)]

theorem overhead (p w v : ℕ) (hw : p+1 ≤ w) (hv : v ≤ 2^w) :
    (2*p+3)*bitPrice w + (v*(p+1)*fee w + fee w) ≤ 2^(17*w) := by
  have h : 0 < w := by omega
  have hf := fee_bound w h
  have h₁ : (2*p+3)*bitPrice w ≤ 3*w*(128*w^2) :=
    Nat.mul_le_mul (by omega) (bitPrice_bound w h)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hv hw) hf
  have h₃ : 0 < (2:ℕ)^w := by positivity
  calc
    _ ≤ 3*w*(128*w^2) + (2^w*w*(512*w^4)+512*w^4) :=
      Nat.add_le_add h₁ (Nat.add_le_add h₂ hf)
    _ ≤ 2^11 * 2^w * w^5 := by
      have h₄ : w^5 ≤ 2^w*w^5 := Nat.le_mul_of_pos_left _ h₃
      linarith only [h₄,Nat.pow_le_pow_right h (by decide : 3 ≤ 5),
        Nat.pow_le_pow_right h (by decide : 4 ≤ 5),Nat.zero_le (w^5)]
    _ ≤ 2^11 * 2^w * (2^w)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = (2:ℕ)^(11+w+w*5) := by rw [pow_add,pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem extra_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p,
      let w := width (adaptiveStage k σ) p
      (2*p+3)*bitPrice w + ((counted k σ p).2*(p+1)*fee w + fee w) ≤ 2^(K*(p+1)^2) := by
  obtain ⟨D,hD⟩ := width_le k σ hk hs
  refine ⟨17*D,fun p => ?_⟩
  intro w
  have hL : prefixLength k σ p ≤ w := by
    rw [prefixLength_eq k σ p (adaptiveStage k σ) (fun _ => rfl) (fun _ => rfl)]
    exact (size_spec (adaptiveStage k σ) p le_rfl).2.2
  have hv := (visits_bound k σ p).trans (Nat.pow_le_pow_right (by decide) hL)
  exact (overhead p w _ (width_pos _ _) hv).trans (Nat.pow_le_pow_right (by decide)
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hD p)))

/-- All previously charged arithmetic and adaptive degrees, plus horizon
construction, prefix indexing, extraction, and padded counter updates.
Stage parameters are given. The charge excludes unrelated memory traffic,
allocation, general control flow and converting the encoded answer to rationals. -/
theorem solver_with_prefixes (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p,
      SearchExecution.decode (execute k σ p).1 = solve k σ p ∧
      (execute k σ p).2 ≤ 2^(K*(p+1)^2) := by
  obtain ⟨A,hA⟩ := SetupCost.solver_with_degrees k σ hk hs
  obtain ⟨B,hB⟩ := extra_bound k σ hk hs
  refine ⟨A+B+1, fun p => ?_⟩
  rw [execute_eq k σ hk hs p]
  refine ⟨(hA p).1,?_⟩
  have ha := (hA p).2.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (show A ≤ A+B by omega)))
  have hb := (hB p).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (show B ≤ A+B by omega)))
  calc
    _ ≤ 2^((A+B)*(p+1)^2) + 2^((A+B)*(p+1)^2) := Nat.add_le_add ha hb
    _ = 2^((A+B)*(p+1)^2+1) := by rw [pow_succ 2 ((A+B)*(p+1)^2),mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      rw [add_mul _ 1,one_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _)



/-- Register bounds for every address used at a visited prefix. The
remainder by 2^l in extract is redundant, even on the final pass. -/
theorem extraction_fits (a : ℕ → Stage) (p q k : ℕ) (hq : q ≤ p)
    (hk : k < 2^(maxH (horizon a) p)) (i : Fin ((a q).m+1)) :
    let w := width a p
    let L := maxH (horizon a) p
    k < 2^w ∧ (coordinate w L k i.val (a q).l).1 < 2^(a q).l ∧
      ∀ r < (a q).l, address w i.val r < w := by
  intro w L
  obtain ⟨hm,hl,hL⟩ := size_spec a p hq
  have hi := i.isLt.trans_le hm
  refine ⟨hk.trans_le (Nat.pow_le_pow_right (by decide) hL),?_,?_⟩
  · rw [(coordinate_spec k hL hi hl).1]
    exact prefixVal_lt _ _
  · intro r hr
    rw [address_eq hi (hr.trans_le hl)]
    have hd := (le_maxH (dims a) hq).trans
      (show maxH (dims a) p ≤ extent a p from Nat.le_add_right _ _)
    unfold dims at hd
    exact (Nat.pair_lt_max_add_one_sq _ _).trans_le
      (Nat.pow_le_pow_left (by omega) _)

end Witsenhausen.Numeric.PrefixCost
