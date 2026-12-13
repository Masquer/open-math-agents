import OMAStatements.S_mo_474584
import Mathlib

namespace OMA.MO474584

open OMA.S_mo_474584

open OMA.S_mo_474584

open scoped TensorProduct

theorem main' : ¬ (
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V),
      Nonempty (((V ⊗[ℚ] V) ⊗[ℚ] V) ≃ₗ[ℚ] (ℚ × ℚ))
   ) := by
  rintro ⟨V, _, _, ⟨e⟩⟩
  have h := e.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_prod,
    Module.finrank_self] at h
  generalize Module.finrank ℚ V = d at h
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d <;> omega
  · have h4 : 4 ≤ d * d := Nat.mul_le_mul hd hd
    have h8 : 8 ≤ d * d * d := Nat.mul_le_mul h4 hd
    linarith

end OMA.MO474584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474584.main) := by
  exact OMA.MO474584.main'
