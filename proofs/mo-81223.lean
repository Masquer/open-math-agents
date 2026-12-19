import OMAStatements.S_mo_81223
import Mathlib

namespace OMA.MO81223

open OMA.S_mo_81223

open OMA.S_mo_81223

theorem main' : 
    ∀ (f : ℝ → ℝ) (s : Set ℝ), ConvexOn ℝ s f →
    ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ a • f x + b • f y
    := by
  intro f s h x hx y hy a b ha hb hab
  exact h.2 hx hy ha hb hab

end OMA.MO81223

theorem OMA.solution : type_of% @OMA.S_mo_81223.main := by
  exact OMA.MO81223.main'
