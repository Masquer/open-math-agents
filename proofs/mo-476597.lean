import OMAStatements.S_mo_476597
import Mathlib

namespace OMA.MO476597

open OMA.S_mo_476597

open OMA.S_mo_476597

theorem main' : 
    ∃ h : (ℕ → ℕ → ℕ) → (ℕ → ℕ),
      Continuous h ∧ ∀ (r : ℕ → ℕ → ℕ) (i : ℕ), h r ≠ r i
    := by
  refine ⟨fun r n => r n n + 1, ?_, ?_⟩
  · apply continuous_pi
    intro n
    have h1 : Continuous (fun r : ℕ → ℕ → ℕ => r n n) :=
      (continuous_apply n).comp (continuous_apply n)
    exact h1.add continuous_const
  · intro r i heq
    have h2 := congrFun heq i
    have h3 : r i i + 1 = r i i := h2
    omega

end OMA.MO476597

theorem OMA.solution : type_of% @OMA.S_mo_476597.main := by
  exact OMA.MO476597.main'
