import OMAStatements.S_mo_321002
import Mathlib

namespace OMA.MO321002

open OMA.S_mo_321002

open OMA.S_mo_321002

theorem main' : 
    ∀ (K E L : Type) [Field K] [Field E] [Field L]
      [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
      [FiniteDimensional K E] [FiniteDimensional E L],
      (∃ NL : Subgroup Kˣ, ∀ k : Kˣ, k ∈ NL ↔ ∃ x : Lˣ, Algebra.norm K (x : L) = (k : K)) ∧
      (∀ x : Lˣ, ∃ y : Eˣ, Algebra.norm K (y : E) = Algebra.norm K (x : L))
    := by
  intro K E L _ _ _ _ _ _ _ _ _
  constructor
  · refine ⟨(Units.map (Algebra.norm K : L →* K)).range, fun k => ?_⟩
    constructor
    · intro hk
      obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hk
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact MonoidHom.mem_range.mpr ⟨x, Units.ext hx⟩
  · intro x
    refine ⟨Units.map (Algebra.norm E : L →* E) x, ?_⟩
    show Algebra.norm K (Algebra.norm E (x : L)) = Algebra.norm K (x : L)
    exact Algebra.norm_norm

end OMA.MO321002

theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  exact OMA.MO321002.main'
