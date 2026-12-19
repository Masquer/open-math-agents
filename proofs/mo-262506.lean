import OMAStatements.S_mo_262506
import Mathlib

namespace OMA.MO262506

open OMA.S_mo_262506

open OMA.S_mo_262506

theorem main' : 
    ∀ (G : Type) [Group G] (H : Subgroup G),
    H ≤ Subgroup.normalizer H ∧
      ∀ g : G, g ∈ Subgroup.normalizer H ↔ ∀ h : G, h ∈ H ↔ g * h * g⁻¹ ∈ H
    := by
  intro G _ H
  exact ⟨Subgroup.le_normalizer, fun g => Subgroup.mem_normalizer_iff⟩

end OMA.MO262506

theorem OMA.solution : type_of% @OMA.S_mo_262506.main := by
  exact OMA.MO262506.main'
