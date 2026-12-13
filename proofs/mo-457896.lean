import OMAStatements.S_mo_457896
import Mathlib

namespace OMA.MO457896

open OMA.S_mo_457896

open OMA.S_mo_457896

theorem main' : 
    ∀ (A : Type) [Ring A] [StarRing A] (u : unitary A),
      ∃ e : A ≃⋆+* A,
        (∀ x : A, e x = (u : A) * x * star (u : A)) ∧
        (∀ x : A, e.symm x = star (u : A) * x * (u : A))
    := by
  intro A _ _ u
  obtain ⟨h1, h2⟩ : star (u : A) * (u : A) = 1 ∧ (u : A) * star (u : A) = 1 := u.2
  refine ⟨{ toFun := fun x => (u : A) * x * star (u : A)
            invFun := fun x => star (u : A) * x * (u : A)
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_
            map_add' := ?_
            map_star' := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · intro x
    show star (u : A) * ((u : A) * x * star (u : A)) * (u : A) = x
    have e : star (u : A) * ((u : A) * x * star (u : A)) * (u : A)
        = (star (u : A) * (u : A)) * x * (star (u : A) * (u : A)) := by noncomm_ring
    rw [e, h1, one_mul, mul_one]
  · intro x
    show (u : A) * (star (u : A) * x * (u : A)) * star (u : A) = x
    have e : (u : A) * (star (u : A) * x * (u : A)) * star (u : A)
        = ((u : A) * star (u : A)) * x * ((u : A) * star (u : A)) := by noncomm_ring
    rw [e, h2, one_mul, mul_one]
  · intro x y
    show (u : A) * (x * y) * star (u : A) = (u : A) * x * star (u : A) * ((u : A) * y * star (u : A))
    have e : (u : A) * x * star (u : A) * ((u : A) * y * star (u : A))
        = (u : A) * x * (star (u : A) * (u : A)) * y * star (u : A) := by noncomm_ring
    rw [e, h1, mul_one]
    simp only [mul_assoc]
  · intro x y
    show (u : A) * (x + y) * star (u : A) = (u : A) * x * star (u : A) + (u : A) * y * star (u : A)
    noncomm_ring
  · intro x
    show (u : A) * star x * star (u : A) = star ((u : A) * x * star (u : A))
    rw [star_mul, star_mul, star_star, mul_assoc]

end OMA.MO457896

theorem OMA.solution : type_of% @OMA.S_mo_457896.main := by
  exact OMA.MO457896.main'
