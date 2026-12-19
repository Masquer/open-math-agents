import OMAStatements.S_mo_118931
import Mathlib

namespace OMA.MO118931

open OMA.S_mo_118931

open OMA.S_mo_118931

theorem main' : 
    ∀ (A : Type) [NormedRing A] (a b : A),
    ‖a * b‖ ≤ ‖a‖ * ‖b‖ ∧ 0 ≤ ‖a‖ ∧ (‖a‖ = 0 ↔ a = 0)
    := by
  intro A _ a b
  exact ⟨norm_mul_le a b, norm_nonneg a, norm_eq_zero⟩

end OMA.MO118931

theorem OMA.solution : type_of% @OMA.S_mo_118931.main := by
  exact OMA.MO118931.main'
