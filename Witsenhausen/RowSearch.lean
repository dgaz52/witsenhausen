module
public import Witsenhausen.NamedRows
@[expose] public section
open MeasureTheory Filter Topology
namespace Witsenhausen.Numeric.Named
open RationalTables

def rows (f g : ℚ → ℚ) (l τ : ℚ) (p n : ℕ) : List (ℕ → Bool) :=
  let L := max (maxH (fun i => size (step f g i)) n) (size (adaptiveStage l τ p))
  ((List.range (2^L)).map (natToBits L)).filter fun s =>
    decide (∀ i : Fin (n+1), accepts f g i s = true)

variable {k σ : ℝ} {f g : ℚ → ℚ} {l τ : ℚ}

theorem represents {s : ℕ → Bool} (h : ∀ i, accepts f g i s = true)
    (l τ : ℚ) (p n : ℕ) :
    ∃ t ∈ rows f g l τ p n, pathPolicy l τ p t = pathPolicy l τ p s := by
  let L := max (maxH (fun i => size (step f g i)) n) (size (adaptiveStage l τ p))
  let t := natToBits L (prefixVal L s)
  have ht : ∀ i < L, t i = s i := fun i hi => natToBits_prefixVal_eq _ _ hi
  refine ⟨t,List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨_,List.mem_range.mpr (prefixVal_lt L s),rfl⟩,decide_eq_true ?_⟩,?_⟩
  · intro i
    have hi : size (step f g i) ≤ L :=
      (le_maxH (fun j => size (step f g j)) (Nat.le_of_lt_succ i.isLt)).trans (le_max_left _ _)
    exact (accepts_eq (fun j hj => ht j (hj.trans_le hi))).trans (h i)
  · have e : (adaptiveStage l τ p).rect t = (adaptiveStage l τ p).rect s :=
      rect_eq fun i hi => ht i (lt_of_lt_of_le hi (le_max_right _ _))
    dsimp only [pathPolicy,packPolicy]
    rw [e]

theorem eventually_extends (f g : ℚ → ℚ) (l τ : ℚ) (p : ℕ) :
    ∀ᶠ n in atTop, ∀ s ∈ rows f g l τ p n,
      ∃ t, (∀ i, accepts f g i t = true) ∧ pathPolicy l τ p s = pathPolicy l τ p t := by
  by_contra hn
  have hbad := frequently_atTop.mp (not_eventually.mp hn)
  push Not at hbad
  choose n hn s hs hfail using hbad
  obtain ⟨t,_,φ,hφ,hlim⟩ := isCompact_univ.tendsto_subseq (x := s) (fun _ => Set.mem_univ _)
  have hpre (m : ℕ) : ∀ᶠ r in atTop, ∀ i < m, s (φ r) i = t i := by
    apply (eventually_all_finite (Set.finite_Iio _)).mpr
    intro i _
    exact (tendsto_pi_nhds.mp hlim i).eventually (show ∀ᶠ x in 𝓝 (t i), x = t i by simp)
  have ht : ∀ i, accepts f g i t = true := by
    intro i
    obtain ⟨r,hr,he⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop i)).and
      (hpre (size (step f g i)))).exists
    have hw := of_decide_eq_true (List.mem_filter.mp (hs (φ r))).2
    exact (accepts_eq he).symm.trans (hw ⟨i,Nat.lt_succ_of_le (hr.trans (hn _))⟩)
  obtain ⟨r,hr⟩ := (hpre (size (adaptiveStage l τ p))).exists
  apply hfail (φ r) t ht
  dsimp only [pathPolicy,packPolicy]
  rw [rect_eq hr]

def query (f g : ℚ → ℚ) (l τ : ℚ) (p n : ℕ) : Option Answer :=
  let w := rows f g l τ p n
  if ∀ s ∈ w, ∀ t ∈ w,
      firstDistance (pathPolicy l τ p s) (pathPolicy l τ p t) p ≤ 4*budgetQ l τ p
  then w.head?.map (pathPolicy l τ p) else none

theorem query_eventual (hk : 0 < k) (hs : 0 < σ) (hf : Names f k) (hg : Names g σ)
    (hu : Unique k σ) {j : ℕ} (hj : ∃ᶠ i in atTop, shape f g i = shape f g j) (p : ℕ) :
    ∀ᶠ n in atTop, (query f g (axis f g f j) (axis f g g j) p n).isSome = true := by
  let l := axis f g f j
  let τ := axis f g g j
  have w := window hk hs hf hg j
  filter_upwards [eventually_extends f g l τ p] with n hn
  obtain ⟨a,b,ha,ho,_⟩ := (optimal_strategies_and_cost hk hs).2.2.2.2.1
  obtain ⟨s,hv,_⟩ := (optimal_iff_path hk hs hf hg ha).mp ho
  obtain ⟨t,ht,_⟩ := represents hv l τ p n
  unfold query
  dsimp only
  split
  · simpa using List.ne_nil_of_mem ht
  next h =>
    exfalso
    apply h
    intro u h1 v h2
    obtain ⟨r,hr,her⟩ := hn u h1
    obtain ⟨z,hz,hez⟩ := hn v h2
    obtain ⟨a₁,ha₁,ho₁⟩ := recurring_optimal hk hs hf hg hj hr
    obtain ⟨a₂,ha₂,ho₂⟩ := recurring_optimal hk hs hf hg hj hz
    have heq := Measure.eq_of_ae_eq (hu a₁ _ a₂ _ ha₁ ha₂ ho₁ ho₂).2
      (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube r)).neg
      (continuous_g_c_in_y _ _ (stringToCode_mem_codeCube z)).neg
    have he : g_c (BParam τ) (HParam τ) (stringToCode r) =
        g_c (BParam τ) (HParam τ) (stringToCode z) := by
      funext x; exact neg_injective (congrFun heq x)
    have he' : exactState l τ r = exactState l τ z := by
      unfold exactState f_min Q_c condLoss R_c
      rw [he]
    have hr' := row_dev w.posL w.posT p r
    have hz' := row_dev w.posL w.posT p z
    dsimp only at hr' hz'
    unfold l τ at he' her hez
    rw [he'] at hr'
    have ht' := triangle hr'.1 hz'.1
    rw [her,hez,← Rat.cast_le (K := ℝ)]
    push_cast
    exact (distance w.posL w.posT p r z p).2.1.trans
      (ht'.trans (by linarith only [hr'.2,hz'.2]))

end Witsenhausen.Numeric.Named
