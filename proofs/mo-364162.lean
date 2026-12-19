import OMAStatements.S_mo_364162
import Mathlib

namespace OMA.MO364162

open OMA.S_mo_364162

open OMA.S_mo_364162

theorem main' : 
    ∀ (K : Type) [TopologicalSpace K] (f : BoundedContinuousFunction K ℝ)
    (S : Set (BoundedContinuousFunction K ℝ)),
    0 ≤ Metric.infDist f S ∧ (f ∈ S → Metric.infDist f S = 0)
    := by
  intro K _ f S
  exact ⟨Metric.infDist_nonneg, fun h => Metric.infDist_zero_of_mem h⟩

end OMA.MO364162

theorem OMA.solution : type_of% @OMA.S_mo_364162.main := by
  exact OMA.MO364162.main'
