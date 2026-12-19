import OMAStatements.S_mo_420201
import Mathlib

namespace OMA.MO420201

open OMA.S_mo_420201

open OMA.S_mo_420201

theorem main' : 
    ∀ (X Y Z : Type) [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (f : X → Y) (g : Y → Z) (kf kg : NNReal),
    LipschitzWith kf f → LipschitzWith kg g →
      LipschitzWith (kg * kf) (g ∘ f) ∧ ∀ x y : X, dist (f x) (f y) ≤ kf * dist x y
    := by
  intro X Y Z _ _ _ f g kf kg hf hg
  exact ⟨hg.comp hf, fun x y => hf.dist_le_mul x y⟩

end OMA.MO420201

theorem OMA.solution : type_of% @OMA.S_mo_420201.main := by
  exact OMA.MO420201.main'
