import OMAStatements.S_mo_464786
import Mathlib

namespace OMA.MO464786

open OMA.S_mo_464786

open OMA.S_mo_464786

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] (c : E) (r : ℝ),
    IsClosed (Metric.sphere c r)
    := by
  intro E _ c r
  exact Metric.isClosed_sphere

end OMA.MO464786

theorem OMA.solution : type_of% @OMA.S_mo_464786.main := by
  exact OMA.MO464786.main'
