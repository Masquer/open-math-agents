import OMAStatements.S_mo_345869
import Mathlib

namespace OMA.MO345869

open OMA.S_mo_345869

open OMA.S_mo_345869

theorem main' : 
    ∀ (f g : ℝ → ℝ), Differentiable ℝ f → Differentiable ℝ g →
    ∀ x : ℝ, deriv (fun y => f y + g y) x = deriv f x + deriv g x
    := by
  intro f g hf hg x
  exact ((hf x).hasDerivAt.add (hg x).hasDerivAt).deriv

end OMA.MO345869

theorem OMA.solution : type_of% @OMA.S_mo_345869.main := by
  exact OMA.MO345869.main'
