module

public import Witsenhausen.OutputWords

@[expose] public section

/-! A second pass over the adaptive degrees fills fixed-width memory.
The first pass determines the maximum and hence the word width.
Mass and noise evaluators read one degree each. Effort positions are
reserved as zeroes to use the same addressing as the three tag arrays. -/
namespace Witsenhausen.Numeric.DegreeCache
open TableStorage SetupCost CellCost EffortCost NoiseCost NoiseFinish ScoreExecution
set_option maxRecDepth 220

variable {z : Params}

def element (z : Params) : Index z → ℕ
  | .inl i => (massOrder z i).1
  | .inr (.inl _) => 0
  | .inr (.inr (r,j,i)) => (noiseOrder z r j i).1

def pad (k σ : ℚ) (p : ℕ) := localSize k σ p (setup (params k σ p)).1

theorem pad_eq (k σ : ℚ) (p : ℕ) : pad k σ p = scale k σ p := by
  rw [pad,setup_eq,scale]

theorem element_bound (k σ : ℚ) (p : ℕ) (u : Index (params k σ p)) :
    element _ u < 2^pad k σ p := by
  rw [pad_eq]
  refine lt_of_le_of_lt ?_ Nat.lt_two_pow_self
  rcases u with i|ij|⟨r,j,i⟩
  · rw [element,(massOrder_spec _ _).1]
    exact (parameters_fit k σ p i).2.2.2
  · exact Nat.zero_le _
  · rw [element,(noiseOrder_spec _ _ _ _).1]
    exact (order_le _ r j i).trans (by unfold scale localSize; omega)

abbrev Cache (z : Params) (w : ℕ) := Vector (BitVec w) (length z)

def fill (z : Params) (w : ℕ) : Cache z w :=
  Vector.ofFn fun i => BitVec.ofNat w (element z ((address z).symm i))

def read {w : ℕ} (a : Cache z w) (u : Index z) : ℕ :=
  let i := offset (indexWidth z w) u
  if h : i < length z then (a[i]'h).toNat else 0

def bank (k σ : ℚ) (p : ℕ) := fill (params k σ p) (pad k σ p)

theorem read_eq (k σ : ℚ) (p : ℕ) (u : Index (params k σ p)) :
    read (bank k σ p) u = element _ u := by
  have h := element_bound k σ p u
  rw [pad_eq] at h
  obtain ⟨he,hl⟩ := offset_valid k σ p u
  unfold bank
  rw [pad_eq,read,dite_eq_left hl]
  simp only [fill,Vector.getElem_ofFn,
    BitVec.toNat_ofNat,he,Fin.eta,Equiv.symm_apply_apply,Nat.mod_eq_of_lt h]

def massAt (k σ : ℚ) (p : ℕ) (i : Fin (params k σ p).cells) (q : ℕ) :=
  let z := params k σ p
  let n := scale k σ p
  let hn := (parameters_fit k σ p i).1
  let v := visit (operandBits n) (moment hn z.R z.cells i.val (2*q+1))
  let t := visit (operandBits n) (machin hn (2*q) (2*q+1))
  let b := MassCost.finishTag n q z.d v.1 t.1
  (b.1, v.2 + t.2 + b.2)

theorem mass_eq (k σ : ℚ) (p : ℕ) (i : Fin (params k σ p).cells) :
    massAt k σ p i (read (bank k σ p) (.inl i)) = MassCost.mass k σ p i := by
  rw [read_eq,element,(massOrder_spec _ _).1]
  rfl

def blockAt (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l)
    (j : Fin (params k σ p).actions) (i : Fin (params k σ p).cells) (q : ℕ) : Block :=
  let z := params k σ p
  let w := operandBits (scale k σ p)
  let hn := (parameters_fit k σ p i).1
  let t := visit w (center hn z.T z.actions j.val)
  let v := visit w (center hn z.R z.cells i.val)
  let a := inputs k σ p r j i
  let b := envelope hn z.H (inputY hn z j i) q
  ⟨t.1,v.1,a.1.1,a.2.1,b.1,b.2.1,(a.1.2+a.2.2+b.2.2)+t.2+v.2⟩

theorem block_eq (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l)
    (j : Fin (params k σ p).actions) (i : Fin (params k σ p).cells) :
    blockAt k σ p r j i (read (bank k σ p) (.inr (.inr (r,j,i)))) = block k σ p r j i := by
  rw [read_eq,element,(noiseOrder_spec _ _ _ _).1]
  rfl

def applyBlock (n d B : ℕ) (b : Block) (h : Good n d B b) :=
  evalCode b n (workspace n) (code h)

def noiseAt (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l)
    (j : Fin (params k σ p).actions) (i : Fin (params k σ p).cells) :=
  let z := params k σ p
  applyBlock (scale k σ p) z.d z.B
    (blockAt k σ p r j i (read (bank k σ p) (.inr (.inr (r,j,i)))))
    (by rw [block_eq]; exact block_good k σ p r j i)

theorem noise_eq (k σ : ℚ) (p : ℕ) (r : RectIdx (params k σ p).m (params k σ p).l)
    (j : Fin (params k σ p).actions) (i : Fin (params k σ p).cells) :
    noiseAt k σ p r j i = noise k σ p r j i := by
  unfold noiseAt
  simp only [block_eq]
  rfl

def table (k σ : ℚ) (p : ℕ) : Entries (params k σ p) :=
  ⟨fun i => (massAt k σ p i (read (bank k σ p) (.inl i))).1,
   fun i j => (effort k σ p i j).1,
   fun r j i => (noiseAt k σ p r j i).1⟩

theorem table_eq (k σ : ℚ) (p : ℕ) : table k σ p = build k σ p := by
  simp only [table,mass_eq,noise_eq,build]

/-- One pass writes the entire contiguous degree cache. During a table
rebuild, the mass and noise regions are each read exactly once. -/
def reads (z : Params) := z.cells + (2^z.l)^(z.m+1)*(z.actions*z.cells)

theorem read_count (z : Params) :
    (∑ _i : Fin z.cells, 1) +
      (∑ _r : RectIdx z.m z.l, ∑ _j : Fin z.actions, ∑ _i : Fin z.cells, 1) = reads z := by
  simp [reads]

theorem transfer_bound (z : Params) :
    length z + reads z ≤ 2*TableTraffic.transfers z := by
  have h : reads z ≤ length z := by unfold length reads; omega
  unfold TableTraffic.transfers
  dsimp only
  omega

theorem storage_width (k σ : ℚ) (p : ℕ) :
    pad k σ p ≤ TableTraffic.register (params k σ p) (scale k σ p) := by
  rw [pad_eq]
  unfold TableTraffic.register ScoreExecution.width
  omega

def transferPrice (k σ : ℚ) (p : ℕ) :=
  let z := params k σ p
  (length z + reads z) * TableTraffic.fee z (scale k σ p)

theorem transferPrice_le (k σ : ℚ) (p : ℕ) :
    transferPrice k σ p ≤ 2*TableTraffic.stagePrice k σ p := by
  unfold transferPrice TableTraffic.stagePrice
  dsimp only
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (transfer_bound _)

end Witsenhausen.Numeric.DegreeCache
