import OMAStatements.S_mo_118130
import Mathlib

namespace OMA.MO118130

open OMA.S_mo_118130

open OMA.S_mo_118130

theorem main' : 
    ∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : α → ℝ),
    0 ≤ f → MeasureTheory.Integrable f μ → ((∫ x, f x ∂μ) = 0 ↔ f =ᵐ[μ] 0)
    := by
  intro α _ μ f hf hfi
  exact MeasureTheory.integral_eq_zero_iff_of_nonneg hf hfi

end OMA.MO118130

theorem OMA.solution : type_of% @OMA.S_mo_118130.main := by
  exact OMA.MO118130.main'
