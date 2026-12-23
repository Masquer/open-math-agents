import OMAStatements.S_mo_181816
import Mathlib

namespace OMA.MO181816

open OMA.S_mo_181816

open OMA.S_mo_181816

theorem main' : 
    ∀ a b : ℝ,
    (polynomialFunctions (Set.Icc a b)).topologicalClosure = ⊤
    := by
  intro a b
  exact polynomialFunctions_closure_eq_top a b

end OMA.MO181816

theorem OMA.solution : type_of% @OMA.S_mo_181816.main := by
  exact OMA.MO181816.main'
