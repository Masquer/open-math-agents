import OMAStatements.S_mo_381910
import Mathlib

namespace OMA.MO381910

open OMA.S_mo_381910

open OMA.S_mo_381910

theorem main' : 
    ∀ (α E : Type) [TopologicalSpace α] [NormedAddCommGroup E]
    (f g : BoundedContinuousFunction α E), ‖f + g‖ ≤ ‖f‖ + ‖g‖
    := by
  intro α E _ _ f g
  exact norm_add_le f g

end OMA.MO381910

theorem OMA.solution : type_of% @OMA.S_mo_381910.main := by
  exact OMA.MO381910.main'
