import OMAStatements.S_mo_464512
import Mathlib

namespace OMA.MO464512

open OMA.S_mo_464512

open OMA.S_mo_464512

theorem main' : 
    ∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A] (D₁ D₂ D₃ : A →ₗ[k] A),
      IsDerivation D₁ →
      IsDerivation D₂ →
      IsDerivation (comm D₁ D₂) ∧
      comm D₁ D₁ = 0 ∧
      comm D₁ (comm D₂ D₃) + comm D₂ (comm D₃ D₁) + comm D₃ (comm D₁ D₂) = 0
    := by
  intro k A _ _ _ D₁ D₂ D₃ h1 h2
  have h1' : ∀ a b : A, D₁ (a * b) = D₁ a * b + a * D₁ b := h1
  have h2' : ∀ a b : A, D₂ (a * b) = D₂ a * b + a * D₂ b := h2
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    have e1 : ∀ x : A, OMA.S_mo_464512.comm D₁ D₂ x = D₁ (D₂ x) - D₂ (D₁ x) := fun _ => rfl
    simp only [e1, h1', h2', map_add]
    noncomm_ring
  · ext x
    show D₁ (D₁ x) - D₁ (D₁ x) = 0
    exact sub_self _
  · ext x
    show D₁ (D₂ (D₃ x) - D₃ (D₂ x)) - (D₂ (D₃ (D₁ x)) - D₃ (D₂ (D₁ x)))
      + (D₂ (D₃ (D₁ x) - D₁ (D₃ x)) - (D₃ (D₁ (D₂ x)) - D₁ (D₃ (D₂ x))))
      + (D₃ (D₁ (D₂ x) - D₂ (D₁ x)) - (D₁ (D₂ (D₃ x)) - D₂ (D₁ (D₃ x)))) = 0
    simp only [map_sub]
    abel

end OMA.MO464512

theorem OMA.solution : type_of% @OMA.S_mo_464512.main := by
  exact OMA.MO464512.main'
