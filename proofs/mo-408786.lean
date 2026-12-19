import OMAStatements.S_mo_408786
import Mathlib

namespace OMA.MO408786

open OMA.S_mo_408786

open OMA.S_mo_408786

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] (f g : BoundedContinuousFunction X ℝ),
    (∀ x : X, ‖f x‖ ≤ ‖f‖) ∧ ‖f + g‖ ≤ ‖f‖ + ‖g‖
    := by
  intro X _ f g
  exact ⟨fun x => f.norm_coe_le_norm x, norm_add_le f g⟩

end OMA.MO408786

theorem OMA.solution : type_of% @OMA.S_mo_408786.main := by
  exact OMA.MO408786.main'
