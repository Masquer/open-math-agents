import OMAStatements.S_mo_469345
import Mathlib

namespace OMA.MO469345

open OMA.S_mo_469345

open OMA.S_mo_469345

theorem main' : 
    ∀ (G : Type) [CommGroup G] (H : Subgroup G),
      ∃ φ : G × G ≃* G × G,
        (∀ g g' : G, φ (g, g') = (g, g⁻¹ * g')) ∧
        (∀ h : H, ∀ g g' : G,
          φ ((h : G) * g, (h : G) * g') = ((h : G) * (φ (g, g')).1, (φ (g, g')).2))
    := by
  intro G _ H
  refine ⟨{ toFun := fun p => (p.1, p.1⁻¹ * p.2)
            invFun := fun p => (p.1, p.1 * p.2)
            left_inv := fun p => Prod.ext rfl (mul_inv_cancel_left p.1 p.2)
            right_inv := fun p => Prod.ext rfl (inv_mul_cancel_left p.1 p.2)
            map_mul' := ?_ }, fun _ _ => rfl, ?_⟩
  · intro p q
    refine Prod.ext rfl ?_
    show (p.1 * q.1)⁻¹ * (p.2 * q.2) = p.1⁻¹ * p.2 * (q.1⁻¹ * q.2)
    rw [mul_inv, mul_mul_mul_comm]
  · intro h g g'
    refine Prod.ext rfl ?_
    show ((h : G) * g)⁻¹ * ((h : G) * g') = g⁻¹ * g'
    rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel, one_mul]

end OMA.MO469345

theorem OMA.solution : type_of% @OMA.S_mo_469345.main := by
  exact OMA.MO469345.main'
