import OMAStatements.S_mo_134444
import Mathlib

namespace OMA.MO134444

open OMA.S_mo_134444

open OMA.S_mo_134444

theorem main' : 
    ∀ (α : Type) [MeasurableSpace α] (mu : MeasureTheory.Measure α)
    (p : ENNReal) [Fact (1 ≤ p)] (f g : MeasureTheory.Lp ℝ p mu),
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ ∧ 0 ≤ ‖f‖
    := by
  intro α _ mu p _ f g
  exact ⟨norm_add_le f g, norm_nonneg f⟩

end OMA.MO134444

theorem OMA.solution : type_of% @OMA.S_mo_134444.main := by
  exact OMA.MO134444.main'
