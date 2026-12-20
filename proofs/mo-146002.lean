import OMAStatements.S_mo_146002
import Mathlib

namespace OMA.MO146002

open OMA.S_mo_146002

open OMA.S_mo_146002

theorem main' : 
    ∀ (σ R : Type) [CommSemiring R] (p : MvPolynomial σ R),
    p ∈ MvPolynomial.symmetricSubalgebra σ R ↔ p.IsSymmetric
    := by
  intro σ R _ p
  exact Iff.rfl

end OMA.MO146002

theorem OMA.solution : type_of% @OMA.S_mo_146002.main := by
  exact OMA.MO146002.main'
