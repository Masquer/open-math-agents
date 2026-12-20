import OMAStatements.S_mo_140760
import Mathlib

namespace OMA.MO140760

open OMA.S_mo_140760

open OMA.S_mo_140760

theorem main' : 
    ∀ (α : Type) [MeasurableSpace α] (s : MeasureTheory.SignedMeasure α),
    s.toJordanDecomposition.toSignedMeasure = s ∧
    MeasureTheory.Measure.MutuallySingular s.toJordanDecomposition.posPart
      s.toJordanDecomposition.negPart
    := by
  intro α _ s
  exact ⟨s.toSignedMeasure_toJordanDecomposition, s.toJordanDecomposition.mutuallySingular⟩

end OMA.MO140760

theorem OMA.solution : type_of% @OMA.S_mo_140760.main := by
  exact OMA.MO140760.main'
