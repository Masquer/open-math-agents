import OMAStatements.S_mo_462371
import Mathlib

namespace OMA.MO462371

open OMA.S_mo_462371

open OMA.S_mo_462371

theorem main' : 
    ∀ (R M N : Type) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (π : M →ₗ[R] N),
      Function.Surjective π →
      ∃ e : Submodule R N ≃o {L : Submodule R M // LinearMap.ker π ≤ L},
        (∀ S, (e S).1 = S.comap π) ∧ (∀ L, e.symm L = L.1.map π)
    := by
  intro R M N _ _ _ _ _ π hπ
  refine ⟨{ toFun := fun S => ⟨S.comap π, (Submodule.comap_mono bot_le : (⊥ : Submodule R N).comap π ≤ S.comap π)⟩
            invFun := fun L => L.1.map π
            left_inv := fun S => Submodule.map_comap_eq_of_surjective hπ S
            right_inv := fun L => Subtype.ext (by
              show (L.1.map π).comap π = L.1
              rw [Submodule.comap_map_eq, sup_eq_left]
              exact L.2)
            map_rel_iff' := ?_ }, fun _ => rfl, fun _ => rfl⟩
  intro S T
  show S.comap π ≤ T.comap π ↔ S ≤ T
  exact Submodule.comap_le_comap_iff_of_surjective hπ

end OMA.MO462371

theorem OMA.solution : type_of% @OMA.S_mo_462371.main := by
  exact OMA.MO462371.main'
