import OMAStatements.S_mo_397315
import Mathlib

namespace OMA.MO397315

open OMA.S_mo_397315

open OMA.S_mo_397315

theorem main' : 
    ∀ (α : Type) [MeasurableSpace α] (mu nu : MeasureTheory.Measure α)
    [mu.HaveLebesgueDecomposition nu],
    mu.singularPart nu + nu.withDensity (mu.rnDeriv nu) = mu
    := by
  intro α _ mu nu _
  exact (MeasureTheory.Measure.haveLebesgueDecomposition_add mu nu).symm

end OMA.MO397315

theorem OMA.solution : type_of% @OMA.S_mo_397315.main := by
  exact OMA.MO397315.main'
