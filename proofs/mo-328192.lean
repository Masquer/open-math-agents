import OMAStatements.S_mo_328192
import Mathlib

namespace OMA.MO328192

open OMA.S_mo_328192

open OMA.S_mo_328192

theorem main' : 
    ∀ (X : Type*) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X],
      CompactSpace X ∧
      (∀ S : Set X, IsCompact S) ∧
      (∀ U V : Set X, IsOpen U → IsCompact U → IsOpen V → IsCompact V → IsCompact (U ∩ V))
    := by
  intro X _ _
  exact ⟨inferInstance, fun S => TopologicalSpace.NoetherianSpace.isCompact S,
    fun U V _ _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

end OMA.MO328192

theorem OMA.solution : type_of% @OMA.S_mo_328192.main := by
  exact OMA.MO328192.main'
