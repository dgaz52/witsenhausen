module

public import Witsenhausen.ChainRounding

@[expose] public section

/-!
# Integrating a finite chain table over the common shift

The table may depend arbitrarily on the first nineteen symbols. Factoring
through the finite word makes measurability and boundedness independent of
the particular entries, including those assigned to overflow.
-/

open MeasureTheory
namespace Witsenhausen.ChainCertificate

theorem table_integrable {h : ℝ} (hh : 0 < h) (u : ℕ → ℝ)
    (F : (ℕ → Fin 722) → ℝ)
    (hF : ∀ s t, (∀ i < 19, s i = t i) → F s = F t) :
    Integrable (fun z => F (chainSymbols h u z)) phase := by
  have _ := hh.ne' -- The symbol formula is used on its positive mesh domain.
  let word := fun (z : ℝ) (i : Fin 19) => chainSymbols h u z i.val
  let table := fun x : Fin 19 → Fin 722 =>
    F (fun i => if hi : i < 19 then x ⟨i,hi⟩ else 721)
  have he : (fun z => F (chainSymbols h u z)) = table ∘ word := by
    funext z
    apply hF
    intro i hi
    simp [hi,word]
  rw [he]
  have hw : Measurable word := by
    apply Measurable.of_eval
    intro i
    have hfloor : Measurable (Int.floor : ℝ → ℤ) := by
      apply measurable_to_countable
      intro n
      rw [Int.preimage_floor_singleton]
      exact measurableSet_Ico
    exact (measurable_of_countable encodeIndex).comp
      (hfloor.comp (show Measurable (fun z : ℝ => u i.val / h + z) by fun_prop))
  have ht : Measurable table := measurable_of_countable _
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x => ‖table x‖)).bddAbove
  refine (integrable_const C).mono' (ht.comp hw).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => hC (Set.mem_range_self (word z))

end Witsenhausen.ChainCertificate
