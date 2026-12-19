import OMAStatements.S_mo_359195
import Mathlib

namespace OMA.MO359195

open OMA.S_mo_359195

open OMA.S_mo_359195

theorem main' : 
    ∀ (X Y : Type),
    (Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Nonempty (X ≃ Y)) ∧
      (Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Cardinal.mk X = Cardinal.mk Y)
    := by
  intro X Y
  have key : Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Nonempty (X ≃ Y) :=
    ⟨fun ⟨e⟩ => ⟨Equiv.ofFreeGroupEquiv e⟩, fun ⟨e⟩ => ⟨FreeGroup.freeGroupCongr e⟩⟩
  exact ⟨key, key.trans Cardinal.eq.symm⟩

end OMA.MO359195

theorem OMA.solution : type_of% @OMA.S_mo_359195.main := by
  exact OMA.MO359195.main'
