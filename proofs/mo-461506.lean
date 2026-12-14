import OMAStatements.S_mo_461506
import Mathlib

namespace OMA.MO461506

open OMA.S_mo_461506

open OMA.S_mo_461506

theorem main' : 
    ∀ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (e : Module.End R M),
      e ∘ₗ e = e →
      IsCompl (LinearMap.range e) (LinearMap.ker e) ∧
      (1 - e) ∘ₗ (1 - e) = 1 - e ∧
      LinearMap.range (1 - e) = LinearMap.ker e ∧
      LinearMap.ker (1 - e) = LinearMap.range e ∧
      (∀ x : M, ∃! p : LinearMap.range e × LinearMap.ker e, x = p.1.1 + p.2.1)
    := by
  intro R M _ _ _ e he
  have hi : IsIdempotentElem e := he
  have hc : IsCompl (LinearMap.range e) (LinearMap.ker e) := LinearMap.IsIdempotentElem.isCompl hi
  refine ⟨hc, hi.one_sub.eq, ?_, ?_, ?_⟩
  · exact (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hi).symm
  · exact (LinearMap.IsIdempotentElem.range_eq_ker_one_sub hi).symm
  · intro x
    obtain ⟨u, hu, huniq⟩ := Submodule.existsUnique_add_of_isCompl_prod hc x
    exact ⟨u, hu.symm, fun y hy => huniq y hy.symm⟩

end OMA.MO461506

theorem OMA.solution : type_of% @OMA.S_mo_461506.main := by
  exact OMA.MO461506.main'
