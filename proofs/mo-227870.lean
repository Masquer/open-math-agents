import OMAStatements.S_mo_227870
import Mathlib

namespace OMA.MO227870

open OMA.S_mo_227870

open OMA.S_mo_227870

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x' : StrongDual ℝ E) (r : ℝ),
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall x' r)
    := by
  intro E _ _ x' r
  exact WeakDual.isCompact_closedBall x' r

end OMA.MO227870

theorem OMA.solution : type_of% @OMA.S_mo_227870.main := by
  exact OMA.MO227870.main'
