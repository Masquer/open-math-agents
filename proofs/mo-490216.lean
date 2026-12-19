import OMAStatements.S_mo_490216
import Mathlib

namespace OMA.MO490216

open OMA.S_mo_490216

open OMA.S_mo_490216

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] (s : Set X) (f : X → ℝ),
    IsCompact s → s.Nonempty → ContinuousOn f s → ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x
    := by
  intro X _ s f hs hne hf
  obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn hne hf
  exact ⟨x, hx, fun y hy => isMaxOn_iff.mp hmax y hy⟩

end OMA.MO490216

theorem OMA.solution : type_of% @OMA.S_mo_490216.main := by
  exact OMA.MO490216.main'
