import OMAStatements.S_mo_96108
import Mathlib

namespace OMA.MO96108

open OMA.S_mo_96108

open OMA.S_mo_96108

theorem main' : ¬ (
    ∀ (A : Type) [Infinite A] (F : Filter A), F.NeBot →
      ∃ U : Ultrafilter A, (U : Filter A) ≤ F ∧ ∀ a : A, (U : Filter A) ≠ pure a
   ) := by
  intro h
  obtain ⟨U, hU, hne⟩ := h ℕ (pure 0) inferInstance
  have hmem : ({0} : Set ℕ) ∈ (U : Filter ℕ) := hU (Filter.mem_pure.mpr (Set.mem_singleton 0))
  obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton 0) hmem
  exact hne x (by rw [hx]; rfl)

end OMA.MO96108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96108.main) := by
  exact OMA.MO96108.main'
