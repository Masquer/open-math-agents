import OMAStatements.S_mo_307731
import Mathlib

namespace OMA.MO307731

open OMA.S_mo_307731

open OMA.S_mo_307731

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (x : E) (r : ℝ),
    μ (Metric.sphere x r) = 0
    := by
  intro E _ _ _ _ _ _ μ _ x r
  exact MeasureTheory.Measure.addHaar_sphere μ x r

end OMA.MO307731

theorem OMA.solution : type_of% @OMA.S_mo_307731.main := by
  exact OMA.MO307731.main'
