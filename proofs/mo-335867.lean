import OMAStatements.S_mo_335867
import Mathlib

namespace OMA.MO335867

open OMA.S_mo_335867

open OMA.S_mo_335867

theorem main' : 
    ∀ (α E : Type) [MeasurableSpace α] (mu : MeasureTheory.Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : α → E),
    MeasureTheory.Integrable f mu → MeasureTheory.Integrable g mu →
      ((∫ x, (f x + g x) ∂mu) = (∫ x, f x ∂mu) + (∫ x, g x ∂mu)) ∧
        ∀ c : ℝ, (∫ x, c • f x ∂mu) = c • (∫ x, f x ∂mu)
    := by
  intro α E _ mu _ _ f g hf hg
  exact ⟨MeasureTheory.integral_add hf hg, fun c => MeasureTheory.integral_smul c f⟩

end OMA.MO335867

theorem OMA.solution : type_of% @OMA.S_mo_335867.main := by
  exact OMA.MO335867.main'
