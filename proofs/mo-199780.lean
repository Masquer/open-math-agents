import OMAStatements.S_mo_199780
import Mathlib

namespace OMA.MO199780

open OMA.S_mo_199780

open OMA.S_mo_199780

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E),
    T.IsSymmetric → ∀ μ : ℂ, Module.End.HasEigenvalue T μ → (starRingEnd ℂ) μ = μ
    := by
  intro E _ _ T hT μ hμ
  exact hT.conj_eigenvalue_eq_self hμ

end OMA.MO199780

theorem OMA.solution : type_of% @OMA.S_mo_199780.main := by
  exact OMA.MO199780.main'
