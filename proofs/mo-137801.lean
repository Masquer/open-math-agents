import OMAStatements.S_mo_137801
import Mathlib

namespace OMA.MO137801

open OMA.S_mo_137801

open OMA.S_mo_137801

theorem main' : 
    ∀ (X : Type) [EMetricSpace X] (s t : Set X),
    dimH (s ∩ t) ≤ min (dimH s) (dimH t) ∧ dimH (s ∪ t) = max (dimH s) (dimH t)
    := by
  intro X _ s t
  exact ⟨le_min (dimH_mono Set.inter_subset_left) (dimH_mono Set.inter_subset_right), dimH_union s t⟩

end OMA.MO137801

theorem OMA.solution : type_of% @OMA.S_mo_137801.main := by
  exact OMA.MO137801.main'
