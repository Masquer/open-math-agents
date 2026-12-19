import OMAStatements.S_mo_11865
import Mathlib

namespace OMA.MO11865

open OMA.S_mo_11865

open OMA.S_mo_11865

theorem main' : 
    ∀ (α : Type) [MeasurableSpace α] (mu : MeasureTheory.Measure α),
    CompleteSpace (MeasureTheory.Lp ℂ 2 mu)
    := by
  intro α _ mu
  exact inferInstance

end OMA.MO11865

theorem OMA.solution : type_of% @OMA.S_mo_11865.main := by
  exact OMA.MO11865.main'
