import OMAStatements.S_mo_275758
import Mathlib

namespace OMA.MO275758

open OMA.S_mo_275758

open OMA.S_mo_275758

theorem main' : 
    ∀ (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
      [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M],
      ∃ e : (KaehlerDifferential R S →ₗ[S] M) ≃ₗ[S] Derivation R S M,
        ∀ f : KaehlerDifferential R S →ₗ[S] M,
          e f = f.compDer (KaehlerDifferential.D R S)
    := by
  intro R S M _ _ _ _ _ _ _
  exact ⟨KaehlerDifferential.linearMapEquivDerivation R S, fun f => rfl⟩

end OMA.MO275758

theorem OMA.solution : type_of% @OMA.S_mo_275758.main := by
  exact OMA.MO275758.main'
