import OMAStatements.S_mo_119332
import Mathlib

namespace OMA.MO119332

open OMA.S_mo_119332

open OMA.S_mo_119332

theorem main' : 
    ∀ (X Y Z : Type) [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (f : X → Y) (g : Y → Z), Isometry f → Isometry g →
    Isometry (g ∘ f) ∧ Function.Injective f
    := by
  intro X Y Z _ _ _ f g hf hg
  exact ⟨hg.comp hf, hf.injective⟩

end OMA.MO119332

theorem OMA.solution : type_of% @OMA.S_mo_119332.main := by
  exact OMA.MO119332.main'
