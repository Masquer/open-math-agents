import OMAStatements.S_mo_420545
import Mathlib

namespace OMA.MO420545

open OMA.S_mo_420545

open OMA.S_mo_420545

theorem main' : 
    ∀ (H : Type) [HeytingAlgebra H],
      (∀ a : H, a ⊔ aᶜ = ⊤) →
      ∀ a b : H, a ⊓ aᶜ = ⊥ ∧ aᶜᶜ = a ∧ a ⇨ b = aᶜ ⊔ b
    := by
  intro H _ hlem a b
  have hcc : aᶜᶜ = a := by
    apply le_antisymm _ le_compl_compl
    have h1 : aᶜᶜ = aᶜᶜ ⊓ (a ⊔ aᶜ) := by rw [hlem a, inf_top_eq]
    rw [h1, inf_sup_left]
    apply sup_le inf_le_right
    have h2 : aᶜᶜ ⊓ aᶜ = ⊥ := by
      rw [inf_comm]
      exact inf_compl_self aᶜ
    rw [h2]
    exact bot_le
  refine ⟨inf_compl_self a, hcc, ?_⟩
  apply le_antisymm
  · have h1 : a ⇨ b = (a ⇨ b) ⊓ (a ⊔ aᶜ) := by rw [hlem a, inf_top_eq]
    rw [h1, inf_sup_left]
    apply sup_le
    · exact le_sup_of_le_right himp_inf_le
    · exact le_sup_of_le_left inf_le_right
  · exact sup_le compl_le_himp le_himp

end OMA.MO420545

theorem OMA.solution : type_of% @OMA.S_mo_420545.main := by
  exact OMA.MO420545.main'
