import OMAStatements.S_mo_441174
import Mathlib

namespace OMA.MO441174

open OMA.S_mo_441174

open OMA.S_mo_441174

theorem main' : 
    ∀ (G A : Type) [Group G] [CommGroup A],
      Function.Bijective
        (fun φ : Abelianization G →* A => φ.comp (Abelianization.of : G →* Abelianization G))
    := by
  intro G A _ _
  constructor
  · intro φ ψ h
    exact Abelianization.hom_ext _ _ h
  · intro f
    refine ⟨Abelianization.lift f, ?_⟩
    show (Abelianization.lift f).comp Abelianization.of = f
    ext x
    simp

end OMA.MO441174

theorem OMA.solution : type_of% @OMA.S_mo_441174.main := by
  exact OMA.MO441174.main'
