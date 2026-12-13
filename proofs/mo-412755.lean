import OMAStatements.S_mo_412755
import Mathlib

namespace OMA.MO412755

open OMA.S_mo_412755

open OMA.S_mo_412755

theorem main' : 
    ∀ {G X : Type} [Group G] [MulAction G X],
      (∀ x : X, x ∈ MulAction.orbit G x) ∧
      (⋃ x : X, MulAction.orbit G x) = Set.univ ∧
      (∀ x y : X,
        MulAction.orbit G x = MulAction.orbit G y ∨
        Disjoint (MulAction.orbit G x) (MulAction.orbit G y))
    := by
  intro G X _ _
  refine ⟨fun x => MulAction.mem_orbit_self x, ?_, ?_⟩
  · exact Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr ⟨x, MulAction.mem_orbit_self x⟩)
  · intro x y
    by_cases h : MulAction.orbit G x = MulAction.orbit G y
    · exact Or.inl h
    · refine Or.inr (Set.disjoint_left.mpr (fun z hzx hzy => h ?_))
      rw [← MulAction.orbit_eq_iff.mpr hzx, ← MulAction.orbit_eq_iff.mpr hzy]

end OMA.MO412755

theorem OMA.solution : type_of% @OMA.S_mo_412755.main := by
  exact OMA.MO412755.main'
