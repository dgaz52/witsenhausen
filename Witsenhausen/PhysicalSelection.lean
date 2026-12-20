module
public import Witsenhausen.OptimalExistence
@[expose] public section

/-! Canonical tie breaking on physical observations by successive penalties. -/
open Set MeasureTheory
noncomputable section
namespace Witsenhausen.PhysicalSelection

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def low (K : Set X) (h : X → ℝ) := sInf (h '' K)

theorem low_spec {K : Set X} (hc : IsCompact K) (hn : K.Nonempty)
    {h : X → ℝ} (hh : Continuous h) :
    (∃ x ∈ K, h x = low K h) ∧ ∀ x ∈ K, low K h ≤ h x := by
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hn hh.continuousOn
  have hl : IsLeast (h '' K) (h x) := by
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  have he : low K h = h x := hl.csInf_eq
  exact ⟨⟨x,hx,he.symm⟩, fun y hy => he.le.trans (hm hy)⟩

def face (K : Set X) (f : X → ℝ) := K ∩ {x | f x = low K f}

theorem face_spec {K : Set X} (hc : IsCompact K) (hn : K.Nonempty)
    {f : X → ℝ} (hf : Continuous f) :
    IsCompact (face K f) ∧ (face K f).Nonempty := by
  obtain ⟨x,hx,e⟩ := (low_spec hc hn hf).1
  exact ⟨hc.inter_right (isClosed_eq hf continuous_const),x,hx,e⟩

/-- No minimizer has to be supplied to evaluate a tie face. -/
theorem penalty {K : Set X} (hc : IsCompact K) (hn : K.Nonempty)
    {f h : X → ℝ} (hf : Continuous f) (hh : Continuous h) :
    low (face K f) h = sSup (range (fun n : ℕ =>
      low K (fun x => h x + (n:ℝ)*(f x - low K f)))) := by
  let P (n : ℕ) (x : X) := h x + (n:ℝ)*(f x - low K f)
  let L := sSup (range (fun n => low K (P n)))
  have hp (n : ℕ) : Continuous (P n) :=
    hh.add (continuous_const.mul (hf.sub continuous_const))
  obtain ⟨hfc,hfn⟩ := face_spec hc hn hf
  obtain ⟨⟨a,ha,ea⟩,hm⟩ := low_spec hfc hfn hh
  have hub : low (face K f) h ∈ upperBounds (range (fun n => low K (P n))) := by
    rintro _ ⟨n,rfl⟩
    apply ((low_spec hc hn (hp n)).2 a ha.1).trans
    have hfa : f a = low K f := ha.2
    simp [P,hfa,ea]
  change low (face K f) h = L
  refine le_antisymm ?_ (csSup_le (range_nonempty _) hub)
  let S (n : ℕ) := K ∩ {x | P n x ≤ L}
  have hcS (n : ℕ) : IsCompact (S n) :=
    hc.inter_right (isClosed_le (hp n) continuous_const)
  have hnS (n : ℕ) : (S n).Nonempty := by
    obtain ⟨x,hx,e⟩ := (low_spec hc hn (hp n)).1
    exact ⟨x,hx,e.le.trans (le_csSup ⟨_,hub⟩ ⟨n,rfl⟩)⟩
  have hd (n : ℕ) : S (n+1) ⊆ S n := by
    rintro x ⟨hx,hx'⟩
    change P (n+1) x ≤ L at hx'
    refine ⟨hx, le_trans ?_ hx'⟩
    change P n x ≤ P (n+1) x
    unfold P
    push_cast
    linarith [(low_spec hc hn hf).2 x hx]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hnS (hcS 0) (fun n => (hcS n).isClosed)
  have hs := mem_iInter.mp hx
  have hxK := (hs 0).1
  have hall (n : ℕ) : h x + (n:ℝ)*(f x - low K f) ≤ L := (hs n).2
  have he : f x = low K f := by
    refine le_antisymm ?_ ((low_spec hc hn hf).2 x hxK)
    by_contra! hlt
    obtain ⟨n,hgt⟩ := exists_nat_gt ((L - h x)/(f x - low K f))
    have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hgt
    linarith [hall n]
  exact (hm x ⟨hxK,he⟩).trans (by simpa using hall 0)

def level (q : ℕ → X → ℝ) : ℕ → Set X
  | 0 => univ
  | i+1 => face (level q i) (q i)

theorem levels [CompactSpace X] [Nonempty X] {q : ℕ → X → ℝ}
    (hq : ∀ n, Continuous (q n)) (n : ℕ) :
    IsCompact (level q n) ∧ (level q n).Nonempty := by
  induction n with
  | zero => exact ⟨isCompact_univ,univ_nonempty⟩
  | succ n ih => exact face_spec ih.1 ih.2 (hq n)

theorem common [CompactSpace X] [Nonempty X] {q : ℕ → X → ℝ}
    (hq : ∀ n, Continuous (q n)) :
    ∃ x, ∀ n, q n x = low (level q n) (q n) := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (level q) (fun _ _ hx => hx.1) (fun i => (levels hq i).2)
    (levels hq 0).1 (fun i => (levels hq i).1.isClosed)
  exact ⟨x,fun n => (mem_iInter.mp hx (n+1)).2⟩

end Witsenhausen.PhysicalSelection
namespace Witsenhausen.PhysicalSelection
open Set MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def score (q : ℕ → X → ℝ) : ℕ → (X → ℝ) → ℝ
  | 0, h => low univ h
  | i+1, h => sSup (range (fun n : ℕ =>
      score q i (fun x => h x + (n:ℝ)*(q i x - score q i (q i)))))

theorem score_eq [CompactSpace X] [Nonempty X] {q : ℕ → X → ℝ}
    (hq : ∀ n, Continuous (q n)) (n : ℕ) (h : X → ℝ) (hh : Continuous h) :
    score q n h = low (level q n) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [score,level,penalty (levels hq n).1 (levels hq n).2 (hq n) hh,ih _ (hq n)]
    apply congrArg sSup
    apply congrArg range
    funext m
    exact ih _ (hh.add (continuous_const.mul ((hq n).sub continuous_const)))

abbrev C := ↥CodeCube

def probes (k σ : ℝ) (r : ℕ → ℝ) : ℕ → C → ℝ
  | 0 => fun c => M_val k σ (2+2*σ) (2+2*σ+2*σ^2) c.val
  | i+1 => fun c => g_c (2+2*σ) (2+2*σ+2*σ^2) c.val (r i)

/-- Select the least decoder value at each observation after earlier ties.
The first state is the least best response at each input. -/
def Selected (k σ : ℝ) (r : ℕ → ℝ) (z : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  Continuous z.2 ∧
  (∀ i, z.2 (r i) = score (probes k σ r) (i+1) (probes k σ r (i+1))) ∧
  (∀ x, z.1 x = sInf {t | IsMinOn
    (condLoss k (fun u => ∫ v : ℝ, (u-z.2 (u+v))^2 ∂stdGauss) x) univ t})

theorem canonical {k σ : ℝ} (hk : 0 < k) (hs : 0 ≤ σ)
    {r : ℕ → ℝ} (hr : DenseRange r) :
    ∃! z : (ℝ → ℝ) × (ℝ → ℝ), Selected k σ r z ∧ IsOptimal k σ z.1 z.2 ∧
      witsCost k σ z.1 z.2 = score (probes k σ r) 0 (probes k σ r 0) ∧
      ∀ f g, Admissible σ f g → witsCost k σ z.1 z.2 ≤ witsCost k σ f g := by
  let B := 2+2*σ
  let H := 2+2*σ+2*σ^2
  have hB : 0 ≤ B := by unfold B; linarith
  let q := probes k σ r
  letI : Nonempty C := codeCube_nonempty.to_subtype
  letI : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_codeCube
  have hq (n : ℕ) : Continuous (q n) := by
    cases n with
    | zero => exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_M_val hk hB σ H)
    | succ i => exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_g_c_code B H (r i))
  obtain ⟨c,hc⟩ := common hq
  have hm : IsMinOn (M_val k σ B H) CodeCube c.val := by
    intro d hd
    have hl := (low_spec (levels hq 0).1 (levels hq 0).2 (hq 0)).2 ⟨d,hd⟩ (mem_univ _)
    exact (hc 0).le.trans hl
  let f := f_min k B H c.val
  let g := g_c B H c.val
  have he : witsCost k σ f g = M_val k σ B H c.val :=
    witsCost_f_min_g_c hk hB H σ c.property
  have hj : witsCost k σ f g = JStar k σ :=
    he.trans (M_val_min_eq_JStar hk hs le_rfl le_rfl c.property hm)
  have hsel : Selected k σ r (f,g) := by
    refine ⟨continuous_g_c_in_y B H c.property, fun i => ?_, fun x => rfl⟩
    exact (hc (i+1)).trans (score_eq hq (i+1) _ (hq (i+1))).symm
  refine ⟨(f,g),⟨hsel,⟨admissible_f_min_g_c hk hB H σ c.property,hj⟩,
    he.trans (hc 0),fun a b hab => hj.le.trans (JStar_le_witsCost hk.le hab)⟩,?_⟩
  intro z hz
  have hg : z.2 = g := by
    apply hr.equalizer hz.1.1 hsel.1
    exact funext fun i => (hz.1.2.1 i).trans (hsel.2.1 i).symm
  refine Prod.ext ?_ hg
  funext x
  change z.1 x = f x
  have hx := hz.1.2.2 x
  rw [hg] at hx
  exact hx

end Witsenhausen.PhysicalSelection
