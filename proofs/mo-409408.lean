import OMAStatements.S_mo_409408
import Mathlib

namespace OMA.MO409408

open OMA.S_mo_409408

open OMA.S_mo_409408

theorem main' : 
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      Nat.card (L ≃ₐ[K] L) = Module.finrank K L
    := by
  intro K L _ _ _ _ _
  exact IsGalois.card_aut_eq_finrank K L

end OMA.MO409408

theorem OMA.solution : type_of% @OMA.S_mo_409408.main := by
  exact OMA.MO409408.main'
