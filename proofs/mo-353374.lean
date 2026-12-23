import OMAStatements.S_mo_353374
import Mathlib

namespace OMA.MO353374

open OMA.S_mo_353374

open OMA.S_mo_353374

theorem main' : 
    ∀ (X : Type) [Lattice X] (a b : X),
    a ⊓ b ≤ a ∧ a ≤ a ⊔ b ∧ a ⊔ (a ⊓ b) = a
    := by
  intro X _ a b
  exact ⟨inf_le_left, le_sup_left, sup_inf_self⟩

end OMA.MO353374

theorem OMA.solution : type_of% @OMA.S_mo_353374.main := by
  exact OMA.MO353374.main'
