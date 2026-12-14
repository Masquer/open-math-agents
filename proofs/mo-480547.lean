import OMAStatements.S_mo_480547
import Mathlib

namespace OMA.MO480547

open OMA.S_mo_480547

open OMA.S_mo_480547

theorem main' : 
    (∀ f : ℝ →+ ℝ, Continuous f → ∀ c x : ℝ, f (c * x) = c * f x) ∧
    (∀ f : ℝ →+ ℚ, Continuous (fun x => (f x : ℝ)) → ∀ x : ℝ, f x = 0)
    := by
  constructor
  · intro f hf c x
    have h := map_real_smul f hf c x
    simpa using h
  · intro f hf x
    have key : ∀ c y : ℝ, ((f (c * y) : ℚ) : ℝ) = c * ((f y : ℚ) : ℝ) := by
      intro c y
      have h := map_real_smul ((Rat.castHom ℝ).toAddMonoidHom.comp f) hf c y
      simpa using h
    by_cases h1 : f 1 = 0
    · have h2 := key x 1
      rw [mul_one, h1, Rat.cast_zero, mul_zero] at h2
      exact_mod_cast h2
    · exfalso
      have h1' : ((f 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h1
      have h2 := key (Real.sqrt 2 / ((f 1 : ℚ) : ℝ)) 1
      have e : Real.sqrt 2 / ((f 1 : ℚ) : ℝ) * ((f 1 : ℚ) : ℝ) = Real.sqrt 2 := by
        field_simp
      rw [e] at h2
      exact irrational_sqrt_two ⟨_, h2⟩

end OMA.MO480547

theorem OMA.solution : type_of% @OMA.S_mo_480547.main := by
  exact OMA.MO480547.main'
