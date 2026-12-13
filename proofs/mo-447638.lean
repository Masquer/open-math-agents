import OMAStatements.S_mo_447638
import Mathlib

namespace OMA.MO447638

open OMA.S_mo_447638

open OMA.S_mo_447638

open scoped TensorProduct

theorem main' : 
    ∀ (R M N : Type) [CommRing R] [AddCommGroup M] [AddCommGroup N]
      [Module R M] [Module R N]
      [Module.Finite R M] [Module.Projective R M]
      [Module.Finite R N] [Module.Projective R N],
      Module.Finite R (M ⊗[R] N) ∧ Module.Projective R (M ⊗[R] N)
    := by
  intro R M N _ _ _ _ _ _ _ _ _
  exact ⟨inferInstance, inferInstance⟩

end OMA.MO447638

theorem OMA.solution : type_of% @OMA.S_mo_447638.main := by
  exact OMA.MO447638.main'
