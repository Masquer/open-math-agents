import OMAStatements.S_mo_475192
import Mathlib

namespace OMA.MO475192

open OMA.S_mo_475192

open OMA.S_mo_475192

theorem main' : 
    ∀ (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Module.Finite k A],
      IsArtinianRing A ∧ IsNoetherianRing A ∧ (∀ P : Ideal A, P.IsPrime → P.IsMaximal)
    := by
  intro k A _ _ _ _
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  refine ⟨hA, ?_, ?_⟩
  · exact isNoetherian_of_tower k (isNoetherian_of_isNoetherianRing_of_finite k A)
  · intro P hP
    have := hP
    infer_instance

end OMA.MO475192

theorem OMA.solution : type_of% @OMA.S_mo_475192.main := by
  exact OMA.MO475192.main'
