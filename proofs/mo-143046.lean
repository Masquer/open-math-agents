import OMAStatements.S_mo_143046
import Mathlib

namespace OMA.MO143046

open OMA.S_mo_143046

open OMA.S_mo_143046

theorem main' : 
    ∀ (s : Set (EuclideanSpace ℝ (Fin 2))), Convex ℝ (convexHull ℝ s)
    := by
  intro s
  exact convex_convexHull ℝ s

end OMA.MO143046

theorem OMA.solution : type_of% @OMA.S_mo_143046.main := by
  exact OMA.MO143046.main'
