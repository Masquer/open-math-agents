import OMAStatements.S_mo_332406
import Mathlib

namespace OMA.MO332406

open OMA.S_mo_332406

open OMA.S_mo_332406

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s t : Set E),
    convexHull ℝ (s ∩ t) ⊆ convexHull ℝ s ∩ convexHull ℝ t
    := by
  intro E _ _ s t
  exact Set.subset_inter (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right)

end OMA.MO332406

theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  exact OMA.MO332406.main'
