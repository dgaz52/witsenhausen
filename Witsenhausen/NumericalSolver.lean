module

public import Witsenhausen.PrefixSearch
public import Witsenhausen.DyadicRounding
public import Witsenhausen.RationalCutoffs
public import Witsenhausen.GaussianCells
public import Witsenhausen.DecoderBounds

@[expose] public section


namespace Witsenhausen.Numeric
open RationalTables

def mid (L : ℕ) {n : ℕ} (i : Fin n) : ℚ :=
  -(L:ℚ) + (i.val + 1/2 : ℚ) * (2 * L / n)

def cellMass (L : ℕ) {n : ℕ} (i : Fin n) (q : ℕ) : ℚ × ℚ :=
  massBounds (mid L i - L / (n:ℚ)) (mid L i + L / (n:ℚ)) q

def decoder {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (y : ℚ) (q : ℕ) : ℚ × ℚ :=
  let L := 2 * |y| + B
  let b := expNegBounds (H * (1 + |y|)) q
  if 0 < b.1 then quotientBounds L (poly r y) (derivPoly r y) b.1 b.2
  else (-L,L)

def noiseLoss {m l : ℕ} (B H : ℕ) (r : RectIdx m l) (t v : ℚ) (q : ℕ) :=
  squareBounds t (decoder B H r (t+v) q)

def narrow (d : ℕ) (a : ℚ × ℚ) : Bool :=
  decide (a.1 ≤ a.2 ∧ a.2 - a.1 < 1 / 2^d)

def Params.cells (z : Params) := max 1 z.nu
def Params.actions (z : Params) := max 1 z.nt

def Params.data (z : Params) (k σ : ℚ) (q : ℕ) :
    Data z.cells z.actions z.m z.l :=
  ⟨by unfold actions; omega,
    fun i => DyadicRounding.lower z.d (cellMass z.R i q).1,
    fun i j => DyadicRounding.lower z.d (k * (mid z.T j - σ * mid z.R i)^2),
    fun r j i => DyadicRounding.lower z.d
      (noiseLoss z.B z.H r (mid z.T j) (mid z.R i) q).1⟩

def Params.checkWidths (z : Params) (q : ℕ) : Bool :=
  decide (∀ i : Fin z.cells, narrow z.d (cellMass z.R i q) = true ∧
    ∀ j : Fin z.actions, ∀ r : RectIdx z.m z.l,
      narrow z.d (noiseLoss z.B z.H r (mid z.T j) (mid z.R i) q) = true)

/-- Stage precision. The run checks the resulting widths before returning data. -/
def Params.degree (z : Params) (extra : ℕ) : ℕ :=
  extra + 8*(z.d + z.R^2 + z.H*(1+z.S) + z.m + 1)

def stage (k σ : ℚ) (extra p : ℕ) : Stage :=
  let z := params k σ p
  ⟨_,_,_,_,z.data k σ (z.degree extra)⟩

structure Answer where
  cost : ℚ
  B : ℕ
  H : ℕ
  R : ℕ
  m : ℕ
  l : ℕ
  rectangle : RectIdx m l
  rows : List ℚ

def solveTables (a : ℕ → Stage) (B H R T p : ℕ) : Answer :=
  let r := selectRect a p
  let z := a p
  ⟨value z.data, B, H, R, z.m, z.l, r,
    List.ofFn fun i => mid T (policy z.data r i)⟩

def run (k σ : ℚ) (p : ℕ) (extra : ℕ := 0) : Option Answer :=
  if k ≤ 0 ∨ σ ≤ 0 ∨ p = 0 then none else
  if (List.range p).all (fun i =>
    let z := params k σ (i+1)
    z.checkWidths (z.degree extra)) then
    let z := params k σ p
    some (solveTables (stage k σ extra) z.B z.H z.R z.T p)
  else none

theorem solveTables_cost {k σ : ℝ} {p : ℕ} (hp : 1 ≤ p) (B H R T : ℕ) :
    (solveTables (analyticStage k σ) B H R T p).cost = vRat k σ p :=
  value_eq_vRat k σ p hp

theorem solveTables_rows {k σ : ℝ} (hk : 0 < k) (hs : 0 < σ) (p B H R : ℕ) :
    (solveTables (analyticStage k σ) B H R (stageT k σ p) p).rows =
    List.ofFn (fun i => mid (stageT k σ p) (bestRowIdx k σ p (selRect k σ p) i)) := by
  unfold solveTables
  rw [selectRect_correct hk hs]
  rfl
end Witsenhausen.Numeric
