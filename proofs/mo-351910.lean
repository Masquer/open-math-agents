import OMAStatements.S_mo_351910
import Mathlib

namespace OMA.MO351910

open OMA.S_mo_351910

open OMA.S_mo_351910

theorem main' : 
    (∀ (G A : Type) [Group G] [CommGroup A]
      (c : G →* G) (ω : G →* A),
      (∀ g : G, c (c g) = g) →
      (∀ g : G, ω (c g) = (ω g)⁻¹) →
      (∀ g : G, c g = g → ω g ^ 2 = 1) ∧
      (∀ g : G, ω (g * c g) = 1)) ∧
    (∃ (G : Type) (_ : Group G) (c : G →* G) (ω : G →* ℤˣ),
      (∀ g : G, c (c g) = g) ∧
      (∀ g : G, ω (c g) = (ω g)⁻¹) ∧
      ∃ g : G, c g = g ∧ ω g ≠ 1)
    := by
  constructor
  · intro G A _ _ c ω hc hω
    constructor
    · intro g hg
      have h := hω g
      rw [hg] at h
      rw [pow_two]
      exact mul_eq_one_iff_eq_inv.mpr h
    · intro g
      rw [map_mul, hω g, mul_inv_cancel]
  · refine ⟨ℤˣ, inferInstance, MonoidHom.id ℤˣ, MonoidHom.id ℤˣ, fun g => rfl, fun g => ?_,
      -1, rfl, by decide⟩
    exact (Int.units_inv_eq_self g).symm

end OMA.MO351910

theorem OMA.solution : type_of% @OMA.S_mo_351910.main := by
  exact OMA.MO351910.main'
