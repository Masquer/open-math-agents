import OMAStatements.S_mo_125260
import Mathlib

namespace OMA.MO125260

open OMA.S_mo_125260

open OMA.S_mo_125260

theorem main' : 
    ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (x : M)
    (f : M →ₗ[R] R) (h : f x = 2), Function.Involutive (Module.reflection h)
    := by
  intro R M _ _ _ x f h
  exact Module.involutive_reflection h

end OMA.MO125260

theorem OMA.solution : type_of% @OMA.S_mo_125260.main := by
  exact OMA.MO125260.main'
