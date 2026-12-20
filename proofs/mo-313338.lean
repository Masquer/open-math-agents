import OMAStatements.S_mo_313338
import Mathlib

namespace OMA.MO313338

open OMA.S_mo_313338

open OMA.S_mo_313338

theorem main' : 
    ∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (E : Type)
    [NormedAddCommGroup E] [CompleteSpace E],
    CompleteSpace (MeasureTheory.Lp E 2 μ)
    := by
  intro α _ μ E _ _
  infer_instance

end OMA.MO313338

theorem OMA.solution : type_of% @OMA.S_mo_313338.main := by
  exact OMA.MO313338.main'
