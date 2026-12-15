import OMAStatements.S_mo_164065
import Mathlib

namespace OMA.MO164065

open OMA.S_mo_164065

open OMA.S_mo_164065

theorem main' : 
    ∀ (A : Type) [CommRing A] (s : Finset A),
      Ideal.span (s : Set A) = ⊤ →
      (∀ f ∈ s, IsNoetherianRing (Localization.Away f)) →
      IsNoetherianRing A
    := by
  intro A _ s hs h
  exact AlgebraicGeometry.isNoetherianRing_of_away s hs (fun f => h f.1 f.2)

end OMA.MO164065

theorem OMA.solution : type_of% @OMA.S_mo_164065.main := by
  exact OMA.MO164065.main'
