import OMAStatements.S_mo_466018
import Mathlib

namespace OMA.MO466018

open OMA.S_mo_466018

open OMA.S_mo_466018

theorem main' : 
    ∀ (p : ℕ) [Fact p.Prime],
      IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) ∧
      Nonempty ((ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) ≃+* ZMod p)
    := by
  intro p _
  exact ⟨PadicInt.maximalIdeal_eq_span_p, ⟨PadicInt.residueField⟩⟩

end OMA.MO466018

theorem OMA.solution : type_of% @OMA.S_mo_466018.main := by
  exact OMA.MO466018.main'
