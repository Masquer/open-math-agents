import OMAStatements.S_mo_505932
import Mathlib

namespace OMA.MO505932

open OMA.S_mo_505932

open OMA.S_mo_505932

theorem main' : 
    ∀ (α X : Type) [MeasurableSpace α] [NormedAddCommGroup X]
    (mu : MeasureTheory.Measure α) (f g : α → X),
    MeasureTheory.AEStronglyMeasurable f mu → MeasureTheory.AEStronglyMeasurable g mu →
      MeasureTheory.AEStronglyMeasurable (f + g) mu
    := by
  intro α X _ _ mu f g hf hg
  exact hf.add hg

end OMA.MO505932

theorem OMA.solution : type_of% @OMA.S_mo_505932.main := by
  exact OMA.MO505932.main'
