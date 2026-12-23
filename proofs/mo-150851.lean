import OMAStatements.S_mo_150851
import Mathlib

namespace OMA.MO150851

open OMA.S_mo_150851

open OMA.S_mo_150851

theorem main' : 
    ∀ (α β γ δ : Type) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (ξ : ProbabilityTheory.Kernel γ δ) (η : ProbabilityTheory.Kernel β γ)
    (κ : ProbabilityTheory.Kernel α β),
    ProbabilityTheory.Kernel.comp (ProbabilityTheory.Kernel.comp ξ η) κ
      = ProbabilityTheory.Kernel.comp ξ (ProbabilityTheory.Kernel.comp η κ)
    := by
  intro α β γ δ _ _ _ _ ξ η κ
  exact ProbabilityTheory.Kernel.comp_assoc ξ η κ

end OMA.MO150851

theorem OMA.solution : type_of% @OMA.S_mo_150851.main := by
  exact OMA.MO150851.main'
