module

public import Witsenhausen.ScoreExecution

@[expose] public section

/-!
# Integer table storage for finite solver stages

Place mass, effort and noise tags in consecutive regions of one fixed-width
array. Every mathematical table address has a unique cell. The payload
count uses the logical bits of the words and excludes runtime headers.
-/
namespace Witsenhausen.Numeric.TableStorage
open ScoreExecution ScoreBits

abbrev Index (z : Params) :=
  Fin z.cells ⊕ (Fin z.cells × Fin z.actions) ⊕
    (RectIdx z.m z.l × Fin z.actions × Fin z.cells)

def length (z : Params) :=
  z.cells + (z.cells*z.actions + (2^z.l)^(z.m+1)*(z.actions*z.cells))

def bits (z : Params) := 2*z.d+1

def address (z : Params) : Index z ≃ Fin (length z) :=
  let noise := (Equiv.prodCongr finFunctionFinEquiv finProdFinEquiv).trans finProdFinEquiv
  let tail := (Equiv.sumCongr finProdFinEquiv noise).trans finSumFinEquiv
  (Equiv.sumCongr (Equiv.refl _) tail).trans finSumFinEquiv

variable {z : Params}

def entry (x : Entries z) : Index z → ℕ
  | .inl i => x.mass i
  | .inr (.inl (i,j)) => x.effort i j
  | .inr (.inr (r,j,i)) => x.noise r j i

structure Store (z : Params) where
  words : Array (BitVec (bits z))
  size : words.size = length z

def pack (x : Entries z) : Store z :=
  ⟨Array.ofFn (fun i => BitVec.ofNat (bits z) (entry x ((address z).symm i))),
    Array.size_ofFn⟩

def fetch (s : Store z) (i : Index z) :=
  let j := address z i
  (s.words[j.val]'(by rw [s.size]; exact j.isLt)).toNat

theorem entry_cap {k σ : ℚ} {w : ℕ} {x : Entries z} (h : Exact k σ x w)
    (i : Index z) : entry x i < 2^bits z := by
  have hl : 2^(2*z.d) < (2:ℕ)^bits z := Nat.pow_lt_pow_right (by decide) (by unfold bits; omega)
  rcases i with a | ⟨a,b⟩ | ⟨r,j,i⟩
  · rw [entry,h.mass]
    exact (h.cap.w _).trans_lt hl
  · rw [entry,h.effort]
    exact (h.cap.a _ _).trans_lt hl
  · rw [entry,h.noise]
    exact (h.cap.h _ _ _).trans_lt hl

theorem fetch_pack {k σ : ℚ} {w : ℕ} {x : Entries z} (h : Exact k σ x w)
    (i : Index z) : fetch (pack x) i = entry x i := by
  simp only [fetch,pack,Array.getElem_ofFn,BitVec.toNat_ofNat]
  rw [Equiv.symm_apply_apply, Nat.mod_eq_of_lt (entry_cap h i)]

def unpack (s : Store z) : Entries z :=
  ⟨fun i => fetch s (.inl i),
    fun i j => fetch s (.inr (.inl (i,j))),
    fun r j i => fetch s (.inr (.inr (r,j,i)))⟩

theorem unpack_pack {k σ : ℚ} {w : ℕ} {x : Entries z} (h : Exact k σ x w) :
    unpack (pack x) = x := by
  simp only [unpack,fetch_pack h,entry]

def store (k σ : ℚ) (p : ℕ) := pack (build k σ p)

theorem stage_roundtrip (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    unpack (store k σ p) = build k σ p := unpack_pack (build_exact k σ hk hs p)

theorem packed_value (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    let x := unpack (store k σ p)
    (reduceAll x (width (scale k σ p))).1 = valueTag z k σ := by
  rw [stage_roundtrip k σ hk hs p]
  exact reduceAll_eq (build_exact k σ hk hs p)

theorem packed_actions (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    let x := unpack (store k σ p)
    ∀ r i, (best x (width (scale k σ p)) r i).1 =
      RationalTables.policy (adaptiveData z k σ) r i := by
  rw [stage_roundtrip k σ hk hs p]
  exact fun r i => (best_eq (build_exact k σ hk hs p) r i).1

def payload (s : Store z) := s.words.size * bits z

theorem length_eq (z : Params) : length z = z.cells +
    (z.cells*z.actions + Fintype.card (RectIdx z.m z.l)*(z.actions*z.cells)) := by
  simp [length,RectIdx]
theorem payload_le (z : Params) (s : Store z) (n : ℕ) (hn : 0 < n)
    (hi : z.cells ≤ n) (ha : z.actions ≤ n) (hd : z.d ≤ n) :
    payload s ≤ Fintype.card (RectIdx z.m z.l)*(16*n^3) := by
  let R := Fintype.card (RectIdx z.m z.l)
  have hr : 1 ≤ R := by unfold R; rw [Search.rectangle_count]; exact Nat.one_le_two_pow
  have h : n*n ≤ R*(n*n) := Nat.le_mul_of_pos_left _ hr
  have h₁ : n ≤ n*n := Nat.le_mul_of_pos_right _ hn
  rw [payload,s.size,length_eq]
  calc
    _ ≤ (n + (n*n + R*(n*n))) * (3*n) :=
      Nat.mul_le_mul (Nat.add_le_add hi (Nat.add_le_add (Nat.mul_le_mul hi ha)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hi)))) (by unfold bits; omega)
    _ ≤ (R*(n*n) + (R*(n*n)+R*(n*n))) * (3*n) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (h₁.trans h) (Nat.add_le_add h le_rfl))
    _ = R*(9*n^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

theorem stage_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, payload (store k σ p) ≤ 2^(K*(p+1)^2) := by
  obtain ⟨C,hC⟩ := indices_linear k σ hk hs
  obtain ⟨E,hE⟩ := scale_bound k σ hk hs
  refine ⟨C^2+4+3*E, fun p => ?_⟩
  let z := params k σ p
  let n := scale k σ p
  have ha : z.actions ≤ n := (EffortCost.bounds k σ p).2.2.2.2
  have hd : z.d ≤ n := (EffortCost.bounds k σ p).2.2.1
  have hi : z.cells ≤ n :=
    (CellCost.parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  have hr : Fintype.card (RectIdx z.m z.l) ≤ 2^(C^2*(p+1)^2) := by
    rw [Search.rectangle_count, ← mul_pow, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (hC p).1 (hC p).2)
  calc
    _ ≤ _ := payload_le z (store k σ p) n (scale_pos k σ p) hi ha hd
    _ ≤ 2^(C^2*(p+1)^2) * (2^4*(2^(E*(p+1)))^3) :=
      Nat.mul_le_mul hr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hE p) _))
    _ = (2:ℕ)^(C^2*(p+1)^2+(4+E*(p+1)*3)) := by rw [pow_add, pow_add, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le (E*p^2)])

def bitsThrough (k σ : ℚ) (p : ℕ) :=
  ∑ q ∈ Finset.range (p+1), payload (store k σ q)

/-- Even if all three tables at every stage are retained simultaneously,
their combined bit payload is singly exponential in the square of precision. -/
theorem storage_bound (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) :
    ∃ K : ℕ, ∀ p, bitsThrough k σ p ≤ 2^(K*(p+1)^2) := by
  obtain ⟨K,hK⟩ := stage_bound k σ hk hs
  refine ⟨1+K,fun p => ?_⟩
  have hp : p+1 ≤ 2^((p+1)^2) := (Nat.lt_two_pow_self (n:=p+1)).le.trans
    (Nat.pow_le_pow_right (by decide) (by nlinarith))
  calc
    _ ≤ ∑ _q ∈ Finset.range (p+1), 2^(K*(p+1)^2) :=
      Finset.sum_le_sum fun q hq => (hK q).trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Finset.mem_range.mp hq) _)))
    _ = (p+1)*2^(K*(p+1)^2) := by simp
    _ ≤ 2^((p+1)^2)*2^(K*(p+1)^2) := Nat.mul_le_mul_right _ hp
    _ = _ := by rw [add_mul 1 K,one_mul,pow_add]

/-- A direct linear address calculation. The rectangular part is a
concatenation of fixed-width digits. The one-bit shifts 2^(l*i) use the
computed product l*i. The stage strides are shared by all reads. -/
def offset (w : ℕ) : Index z → ℕ
  | .inl i => i.val
  | .inr (.inl (i,j)) => z.cells + (j.val + Bits.school w z.actions i.val)
  | .inr (.inr (r,j,i)) =>
    let t := ∑ b : Fin (z.m+1), Bits.school w (r b).val (2^(Bits.school w z.l b.val))
    z.cells + (z.cells*z.actions + ((i.val + Bits.school w z.cells j.val) +
      Bits.school w (z.actions*z.cells) t))

def indexWidth (z : Params) (n : ℕ) := 2*n + z.l*(z.m+1)+1

theorem offset_eq (z : Params) (n : ℕ) (hi : z.cells ≤ n) (ha : z.actions ≤ n)
    (hm : z.m ≤ n) (x : Index z) :
    offset (indexWidth z n) x = (address z x).val := by
  let w := indexWidth z n
  have hn : n < 2^w :=
    (show n ≤ w by unfold w indexWidth; omega).trans_lt Nat.lt_two_pow_self
  rcases x with i | ⟨i,j⟩ | ⟨r,j,i⟩
  · rfl
  · rw [offset,Bits.school_eq _ _ _ (i.isLt.trans_le hi |>.trans hn)]
    rfl
  · have ht : ∑ b : Fin (z.m+1), Bits.school w (r b).val (2^(Bits.school w z.l b.val)) =
        (finFunctionFinEquiv r).val := by
      rw [finFunctionFinEquiv_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb : b.val ≤ n := (Nat.le_of_lt_succ b.isLt).trans hm
      have hl : z.l*b.val < w := (Nat.mul_le_mul_left z.l b.isLt.le).trans_lt
        (by unfold w indexWidth; omega)
      rw [Bits.school_eq _ _ _ (hb.trans_lt hn),Bits.school_eq _ _ _
        (Nat.pow_lt_pow_right (by decide : 1 < 2) hl),pow_mul]
    have hr : (finFunctionFinEquiv r).val < 2^w := by
      refine (finFunctionFinEquiv r).isLt.trans_le ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold w indexWidth; omega)
    dsimp only [offset]
    rw [ht, Bits.school_eq _ _ _ (j.isLt.trans_le ha |>.trans hn), Bits.school_eq _ _ _ hr]
    rfl

theorem offset_valid (k σ : ℚ) (p : ℕ) :
    let z := params k σ p
    let w := indexWidth z (scale k σ p)
    ∀ x : Index z, offset w x = (address z x).val ∧ offset w x < length z := by
  intro z w x
  have hi : z.cells ≤ scale k σ p :=
    (CellCost.parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  have he := offset_eq z _ hi (EffortCost.bounds k σ p).2.2.2.2
    (NoiseCost.rect_bounds k σ p).1 x
  exact ⟨he, he.trans_lt (address z x).isLt⟩



theorem length_fits (z : Params) (n : ℕ) (hi : z.cells ≤ n) (ha : z.actions ≤ n) :
    length z ≤ 2^indexWidth z n := by
  let R := (2^z.l)^(z.m+1)
  have hr : 0 < R := by unfold R; positivity
  have h : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hp := Nat.mul_le_mul h h
  have h₁ : n+n*n ≤ 2^n*2^n := by nlinarith
  have h₂ : n*n ≤ 2^n*2^n := Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ n+(n*n+R*(n*n)) :=
      Nat.add_le_add hi (Nat.add_le_add (Nat.mul_le_mul hi ha)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hi)))
    _ ≤ R*(2^n*2^n)+R*(2^n*2^n) := by
      rw [← add_assoc]
      exact Nat.add_le_add (h₁.trans (Nat.le_mul_of_pos_left _ hr)) (Nat.mul_le_mul_left _ h₂)
    _ = _ := by
      unfold R indexWidth
      rw [pow_succ 2 (2*n+z.l*(z.m+1)), pow_add 2 (2*n), pow_mul 2 z.l,
        two_mul n,pow_add 2 n,mul_two,mul_comm ((2:ℕ)^n * 2^n)]

theorem indexed_lookup (k σ : ℚ) (hk : 0 < k) (hs : 0 < σ) (p : ℕ) :
    let z := params k σ p
    let F := store k σ p
    let w := indexWidth z (scale k σ p)
    ∀ x : Index z,
      let i := offset w x
      i < 2^w ∧ ∃ h : i < F.words.size, (F.words[i]'h).toNat = entry (build k σ p) x := by
  intro z F w x i
  obtain ⟨he,hl⟩ := offset_valid k σ p x
  have hi : z.cells ≤ scale k σ p :=
    (CellCost.parameters_fit k σ p ⟨0, by unfold Params.cells; omega⟩).2.2.1
  have hf : i < F.words.size := by rw [F.size]; exact hl
  refine ⟨hl.trans_le (length_fits z _ hi (EffortCost.bounds k σ p).2.2.2.2),hf,?_⟩
  have ht : i = (address z x).val := he
  rw [← fetch_pack (build_exact k σ hk hs p) x]
  simp only [fetch]
  unfold F
  simp only [ht]
  rfl

end Witsenhausen.Numeric.TableStorage

