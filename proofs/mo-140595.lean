import OMAStatements.S_mo_140595
import Mathlib

namespace OMA.MO140595

open OMA.S_mo_140595

open OMA.S_mo_140595

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (f : ℕ → X) (a b : X),
    Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto f Filter.atTop (nhds b) → a = b
    := by
  intro X _ _ f a b ha hb
  exact tendsto_nhds_unique ha hb

end OMA.MO140595

theorem OMA.solution : type_of% @OMA.S_mo_140595.main := by
  exact OMA.MO140595.main'
