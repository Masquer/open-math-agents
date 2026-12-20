import OMAStatements.S_mo_121589
import Mathlib

namespace OMA.MO121589

open OMA.S_mo_121589

open OMA.S_mo_121589

theorem main' : 
    ∀ m : ℕ,
    Function.Periodic (fun τ : ℂ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * τ)) 1
    := by
  intro m τ
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * (τ + 1)) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * τ)
  have e : 2 * (Real.pi : ℂ) * Complex.I * m * (τ + 1) = 2 * (Real.pi : ℂ) * Complex.I * m * τ + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

end OMA.MO121589

theorem OMA.solution : type_of% @OMA.S_mo_121589.main := by
  exact OMA.MO121589.main'
