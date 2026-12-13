import OMAStatements.S_mo_407854
import Mathlib

namespace OMA.MO407854

open OMA.S_mo_407854

open OMA.S_mo_407854

theorem main' : 
    ∀ (G : Type) [Group G],
      Function.Surjective (Abelianization.of : G →* Abelianization G) ∧
      (Abelianization.of : G →* Abelianization G).ker = commutator G ∧
      (∀ (A : Type) [CommGroup A],
        Function.Bijective (fun (F : Abelianization G →* A) => F.comp Abelianization.of))
    := by
  intro G _
  refine ⟨?_, by simp, ?_⟩
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, rfl⟩
  · intro A _
    constructor
    · intro φ ψ h
      exact Abelianization.hom_ext _ _ h
    · intro f
      refine ⟨Abelianization.lift f, ?_⟩
      show (Abelianization.lift f).comp Abelianization.of = f
      ext x
      simp

end OMA.MO407854

theorem OMA.solution : type_of% @OMA.S_mo_407854.main := by
  exact OMA.MO407854.main'
