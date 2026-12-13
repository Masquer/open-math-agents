import OMAStatements.S_mo_460455
import Mathlib

namespace OMA.MO460455

open OMA.S_mo_460455

open OMA.S_mo_460455

theorem main' : 
    (∀ (A : Type) [Ring A] [Algebra ℂ A] (u : Aˣ) (a : A),
      spectrum ℂ ((u : A) * a * ((u⁻¹ : Aˣ) : A)) = spectrum ℂ a) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      (u : H ≃ₗᵢ[ℂ] H) (J : H ≃ₛₗᵢ[starRingEnd ℂ] H),
      ∃ W : H ≃ₗᵢ[ℂ] H, ∀ x : H, W x = u (J (u (J x))))
    := by
  constructor
  · intro A _ _ u a
    exact spectrum.units_conjugate
  · intro H _ _ u J
    exact ⟨(J.trans u).trans (J.trans u), fun x => rfl⟩

end OMA.MO460455

theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  exact OMA.MO460455.main'
