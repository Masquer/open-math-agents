import OMAStatements.S_mo_157952
import Mathlib

namespace OMA.MO157952

open OMA.S_mo_157952

open OMA.S_mo_157952

open MeasureTheory MeasureTheory.Measure TopologicalSpace

theorem main' : 
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (K₀ : PositiveCompacts G),
    (haarMeasure K₀).IsMulLeftInvariant ∧ haarMeasure K₀ K₀ = 1 ∧
      ∀ mu : Measure G, SigmaFinite mu → mu.IsMulLeftInvariant →
        (mu K₀ = 1 ↔ haarMeasure K₀ = mu)
    := by
  intro G _ _ _ _ _ _ K₀
  refine ⟨inferInstance, MeasureTheory.Measure.haarMeasure_self,
    fun mu _ _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e := MeasureTheory.Measure.haarMeasure_unique mu K₀
    rw [h, one_smul] at e
    exact e.symm
  · rw [← h]
    exact MeasureTheory.Measure.haarMeasure_self

end OMA.MO157952

theorem OMA.solution : type_of% @OMA.S_mo_157952.main := by
  exact OMA.MO157952.main'
