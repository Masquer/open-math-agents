import OMAStatements.S_mo_491711
import Mathlib

namespace OMA.MO491711

open OMA.S_mo_491711

open OMA.S_mo_491711

theorem main' : 
    (∀ (X : Type) (U : Ultrafilter X), RK U U) ∧
    (∀ (X Y Z : Type) (U : Ultrafilter X) (V : Ultrafilter Y) (W : Ultrafilter Z),
      RK U V → RK V W → RK U W) ∧
    (∀ (X Y : Type) (x : X) (V : Ultrafilter Y), RK (pure x) V) ∧
    (∀ (X Y : Type) (U : Ultrafilter X) (y : Y), RK U (pure y) → ∃ x : X, U = pure x)
    := by
  unfold RK
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X U
    exact ⟨id, Ultrafilter.map_id U⟩
  · rintro X Y Z U V W ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f ∘ g, ?_⟩
    rw [← Ultrafilter.map_map, hg, hf]
  · intro X Y x V
    refine ⟨fun _ => x, ?_⟩
    apply Ultrafilter.coe_injective
    show Filter.map (fun _ => x) (V : Filter Y) = pure x
    exact Filter.map_const
  · rintro X Y U y ⟨f, hf⟩
    exact ⟨f y, by rw [← hf, Ultrafilter.map_pure]⟩

end OMA.MO491711

theorem OMA.solution : type_of% @OMA.S_mo_491711.main := by
  exact OMA.MO491711.main'
