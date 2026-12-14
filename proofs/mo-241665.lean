import OMAStatements.S_mo_241665
import Mathlib

namespace OMA.MO241665

open OMA.S_mo_241665

open OMA.S_mo_241665

theorem main' : 
    ∀ (M : Type) [AddCommGroup M] [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M],
      ∃ d : ℕ, Nonempty (M ≃+ (Fin d → ℤ))
    := by
  intro M _ _ _
  exact ⟨Module.finrank ℤ M, ⟨(Module.finBasis ℤ M).equivFun.toAddEquiv⟩⟩

end OMA.MO241665

theorem OMA.solution : type_of% @OMA.S_mo_241665.main := by
  exact OMA.MO241665.main'
