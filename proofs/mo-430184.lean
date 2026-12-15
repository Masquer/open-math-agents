import OMAStatements.S_mo_430184
import Mathlib

namespace OMA.MO430184

open OMA.S_mo_430184

open OMA.S_mo_430184

theorem main' : 
    ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N],
      Nonempty (M × ℝ ≃ₜ N × ℝ) → Nonempty (ContinuousMap.HomotopyEquiv M N)
    := by
  intro M N _ _ ⟨e⟩
  have key : ∀ (X : Type) [TopologicalSpace X],
      Nonempty (ContinuousMap.HomotopyEquiv X (X × ℝ)) := by
    intro X _
    refine ⟨⟨⟨fun x => (x, 0), by fun_prop⟩, ⟨Prod.fst, continuous_fst⟩,
      ⟨ContinuousMap.Homotopy.refl _⟩,
      ⟨⟨⟨fun p => (p.2.1, (p.1 : ℝ) * p.2.2), by fun_prop⟩, ?_, ?_⟩⟩⟩⟩
    · intro p
      simp
    · intro p
      simp
  obtain ⟨a⟩ := key M
  obtain ⟨b⟩ := key N
  exact ⟨(a.trans e.toHomotopyEquiv).trans b.symm⟩

end OMA.MO430184

theorem OMA.solution : type_of% @OMA.S_mo_430184.main := by
  exact OMA.MO430184.main'
