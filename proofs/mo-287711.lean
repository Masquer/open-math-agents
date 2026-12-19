import OMAStatements.S_mo_287711
import Mathlib

namespace OMA.MO287711

open OMA.S_mo_287711

open OMA.S_mo_287711

open Filter Topology

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X],
    (∀ [SequentialSpace X] (s : Set X), IsSeqClosed s ↔ IsClosed s) ∧
      (∀ [FrechetUrysohnSpace X] (s : Set X) (a : X),
          a ∈ closure s ↔ ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 a)) ∧
        (∀ [FrechetUrysohnSpace X] (s : Set X), IsSeqClosed s → IsClosed s) ∧
          (∀ [FirstCountableTopology X] (s : Set X) (a : X), a ∈ closure s →
              ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 a))
    := by
  intro X _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _
    exact isSeqClosed_iff_isClosed
  · intro _ _ _
    exact mem_closure_iff_seq_limit
  · intro _ _ h
    exact isSeqClosed_iff_isClosed.mp h
  · intro _ _ _ h
    exact mem_closure_iff_seq_limit.mp h

end OMA.MO287711

theorem OMA.solution : type_of% @OMA.S_mo_287711.main := by
  exact OMA.MO287711.main'
