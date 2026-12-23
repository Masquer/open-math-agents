import OMAStatements.S_mo_112295
import Mathlib

namespace OMA.MO112295

open OMA.S_mo_112295

open OMA.S_mo_112295

theorem main' : 
    ∀ (f : ℂ → ℂ), Differentiable ℂ f → (∀ z, f z ≠ 0) →
    Differentiable ℂ (fun z => (f z)⁻¹)
    := by
  intro f hf h
  exact hf.inv h

end OMA.MO112295

theorem OMA.solution : type_of% @OMA.S_mo_112295.main := by
  exact OMA.MO112295.main'
