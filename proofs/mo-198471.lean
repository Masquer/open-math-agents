import OMAStatements.S_mo_198471
import Mathlib

namespace OMA.MO198471

open OMA.S_mo_198471

open OMA.S_mo_198471

theorem main' : 
    ∀ (x ε₁ ε₂ : ℝ), ε₁ ≤ ε₂ →
    {t : ℝ | ε₂ ≤ |x - t|} ⊆ {t : ℝ | ε₁ ≤ |x - t|}
    := by
  intro x e1 e2 h t ht
  exact le_trans h ht

end OMA.MO198471

theorem OMA.solution : type_of% @OMA.S_mo_198471.main := by
  exact OMA.MO198471.main'
