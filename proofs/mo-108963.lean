import OMAStatements.S_mo_108963
import Mathlib

namespace OMA.MO108963

open OMA.S_mo_108963

open OMA.S_mo_108963

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ),
    Differentiable ℝ f → (∀ x, fderiv ℝ f x = 0) → ∀ x y, f x = f y
    := by
  intro E _ _ f hf h x y
  exact is_const_of_fderiv_eq_zero hf h x y

end OMA.MO108963

theorem OMA.solution : type_of% @OMA.S_mo_108963.main := by
  exact OMA.MO108963.main'
