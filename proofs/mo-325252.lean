import OMAStatements.S_mo_325252
import Mathlib

namespace OMA.MO325252

open OMA.S_mo_325252

open OMA.S_mo_325252

theorem main' : 
    ∀ (G A : Type) [Group G] [AddCommGroup A] [Module ℝ A]
    (ρ : G →* (A ≃ₗ[ℝ] A)) (g h : G) (a : A),
    ρ 1 a = a ∧ ρ (g * h) a = ρ g (ρ h a)
    := by
  intro G A _ _ _ ρ g h a
  constructor
  · simp
  · simp

end OMA.MO325252

theorem OMA.solution : type_of% @OMA.S_mo_325252.main := by
  exact OMA.MO325252.main'
