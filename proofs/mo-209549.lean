import OMAStatements.S_mo_209549
import Mathlib

namespace OMA.MO209549

open OMA.S_mo_209549

open OMA.S_mo_209549

theorem main' : 
    ∀ (G X : Type) [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (pi : G → X ≃ₗᵢ[ℝ] X),
    (∀ g h v, pi (g * h) v = pi g (pi h v)) → (∀ v, pi 1 v = v) →
      (∀ g v, ‖pi g v‖ = ‖v‖) ∧
        (∀ (g : G) (a : ℝ) (u v : X), pi g (a • u + v) = a • pi g u + pi g v) ∧
          (∀ g v, pi g⁻¹ (pi g v) = v) ∧
            (∀ g u v, pi g u = pi g v → u = v)
    := by
  intro G X _ _ _ pi hmul hone
  refine ⟨fun g v => ?_, fun g a u v => ?_, fun g v => ?_, fun g u v h => (pi g).injective h⟩
  · simp
  · simp
  · rw [← hmul, inv_mul_cancel, hone]

end OMA.MO209549

theorem OMA.solution : type_of% @OMA.S_mo_209549.main := by
  exact OMA.MO209549.main'
