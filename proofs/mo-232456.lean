import OMAStatements.S_mo_232456
import Mathlib

namespace OMA.MO232456

open OMA.S_mo_232456

open OMA.S_mo_232456

theorem main' : 
    ∀ (f : ℝ → ℝ), LocallyBoundedVariationOn f Set.univ →
    ∀ᵐ x : ℝ, DifferentiableAt ℝ f x
    := by
  intro f hf
  exact hf.ae_differentiableAt

end OMA.MO232456

theorem OMA.solution : type_of% @OMA.S_mo_232456.main := by
  exact OMA.MO232456.main'
