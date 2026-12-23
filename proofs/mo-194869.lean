import OMAStatements.S_mo_194869
import Mathlib

namespace OMA.MO194869

open OMA.S_mo_194869

open OMA.S_mo_194869

theorem main' : 
    ∀ (f : ℝ → ℝ) (x x₀ : ℝ) (n : ℕ), x₀ ≠ x →
    ContDiffOn ℝ n f (Set.uIcc x₀ x) →
    DifferentiableOn ℝ (iteratedDerivWithin n f (Set.uIcc x₀ x)) (Set.uIoo x₀ x) →
    ∃ x' ∈ Set.uIoo x₀ x, f x - taylorWithinEval f n (Set.uIcc x₀ x) x₀ x =
      iteratedDerivWithin (n + 1) f (Set.uIcc x₀ x) x' * (x - x₀) ^ (n + 1)
        / (Nat.factorial (n + 1))
    := by
  intro f x x₀ n h hf hf'
  exact taylor_mean_remainder_lagrange h hf hf'

end OMA.MO194869

theorem OMA.solution : type_of% @OMA.S_mo_194869.main := by
  exact OMA.MO194869.main'
