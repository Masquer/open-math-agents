import OMAStatements.S_mo_135493
import Mathlib

namespace OMA.MO135493

open OMA.S_mo_135493

open OMA.S_mo_135493

open scoped TensorProduct

theorem main' : 
    ∀ (R M N : Type) [CommRing R] [AddCommGroup M] [AddCommGroup N]
      [Module R M] [Module R N],
      Nonempty (M ≃ₗ[R] R) → Nonempty (N ≃ₗ[R] R) → Nonempty ((M ⊗[R] N) ≃ₗ[R] R)
    := by
  intro R M N _ _ _ _ _ h1 h2
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := h2
  exact ⟨(TensorProduct.congr e1 e2).trans (TensorProduct.lid R R)⟩

end OMA.MO135493

theorem OMA.solution : type_of% @OMA.S_mo_135493.main := by
  exact OMA.MO135493.main'
