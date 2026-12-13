import OMAStatements.S_mo_233891
import Mathlib

namespace OMA.MO233891

open OMA.S_mo_233891

open OMA.S_mo_233891

theorem main' : 
    (∀ (K : Type) [Field K],
      ∃ (L : Type) (_ : Field L) (_ : Algebra K L), IsAlgClosure K L) ∧
    (∀ (K L₁ L₂ : Type) [Field K] [Field L₁] [Field L₂]
      [Algebra K L₁] [Algebra K L₂] [IsAlgClosure K L₁] [IsAlgClosure K L₂],
      Nonempty (L₁ ≃ₐ[K] L₂))
    := by
  constructor
  · intro K _
    exact ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance⟩
  · intro K L₁ L₂ _ _ _ _ _ _ _
    exact ⟨IsAlgClosure.equiv K L₁ L₂⟩

end OMA.MO233891

theorem OMA.solution : type_of% @OMA.S_mo_233891.main := by
  exact OMA.MO233891.main'
