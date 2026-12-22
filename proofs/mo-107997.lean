import OMAStatements.S_mo_107997
import Mathlib

namespace OMA.MO107997

open OMA.S_mo_107997

open OMA.S_mo_107997

theorem main' : 
    ∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V],
      (∀ S : Subspace K V, Module.finrank K S = 1 →
        Module.finrank K S.dualAnnihilator + 1 = Module.finrank K V) ∧
      (∀ T : Subspace K (Module.Dual K V), Module.finrank K T + 1 = Module.finrank K V →
        Module.finrank K T.dualCoannihilator = 1)
    := by
  intro K _ V _ _ _
  refine ⟨fun S hS => ?_, fun T hT => ?_⟩
  · have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    omega
  · have h := Subspace.finrank_add_finrank_dualCoannihilator_eq T
    omega

end OMA.MO107997

theorem OMA.solution : type_of% @OMA.S_mo_107997.main := by
  exact OMA.MO107997.main'
