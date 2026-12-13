import OMAStatements.S_mo_286949
import Mathlib

namespace OMA.MO286949

open OMA.S_mo_286949

open OMA.S_mo_286949

open TopologicalSpace

theorem main' : 
    (∀ (X : Type) [TopologicalSpace X] (U : Opens X) (ι : Type) (V : ι → Opens X),
      U ⊓ (⨆ i, V i) = ⨆ i, (U ⊓ V i)) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f →
        ∃ φ : Opens Y → Opens X,
          φ ⊥ = ⊥ ∧ φ ⊤ = ⊤ ∧
          (∀ U V, φ (U ⊓ V) = φ U ⊓ φ V) ∧
          (∀ (ι : Type) (V : ι → Opens Y), φ (⨆ i, V i) = ⨆ i, φ (V i)))
    := by
  constructor
  · intro X _ U ι V
    exact inf_iSup_eq U V
  · intro X Y _ _ f hf
    refine ⟨fun U => Opens.comap (ContinuousMap.mk f hf) U, ?_, ?_, ?_, ?_⟩
    · exact map_bot (Opens.comap (ContinuousMap.mk f hf))
    · exact map_top (Opens.comap (ContinuousMap.mk f hf))
    · intro U V
      exact map_inf (Opens.comap (ContinuousMap.mk f hf)) U V
    · intro ι V
      exact map_iSup (Opens.comap (ContinuousMap.mk f hf)) V

end OMA.MO286949

theorem OMA.solution : type_of% @OMA.S_mo_286949.main := by
  exact OMA.MO286949.main'
