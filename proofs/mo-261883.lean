import OMAStatements.S_mo_261883
import Mathlib

namespace OMA.MO261883

open OMA.S_mo_261883

open OMA.S_mo_261883

theorem main' : 
    ∀ (X : Type) [MetricSpace X] (u : ℕ → X) (a : X) (φ : ℕ → ℕ),
    StrictMono φ → Filter.Tendsto u Filter.atTop (nhds a) →
    Filter.Tendsto (u ∘ φ) Filter.atTop (nhds a)
    := by
  intro X _ u a φ hφ h
  exact h.comp hφ.tendsto_atTop

end OMA.MO261883

theorem OMA.solution : type_of% @OMA.S_mo_261883.main := by
  exact OMA.MO261883.main'
