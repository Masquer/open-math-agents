import OMAStatements.S_mo_222839
import Mathlib

namespace OMA.MO222839

open OMA.S_mo_222839

open OMA.S_mo_222839

theorem main' : 
    ∀ (R M : Type) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
      [Module.Finite R M] (x : M),
      Submodule.span R {x} ⊔ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) = ⊤ →
        Submodule.span R {x} = ⊤
    := by
  intro R M _ _ _ _ _ x h
  have hfg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
  have hj : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := IsLocalRing.maximalIdeal_le_jacobson ⊥
  exact top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot hfg hj (le_of_eq h.symm))

end OMA.MO222839

theorem OMA.solution : type_of% @OMA.S_mo_222839.main := by
  exact OMA.MO222839.main'
