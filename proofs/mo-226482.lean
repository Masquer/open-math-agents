import OMAStatements.S_mo_226482
import Mathlib

namespace OMA.MO226482

open OMA.S_mo_226482

open OMA.S_mo_226482

theorem main' : 
    (∀ (α : Type) (F : Filter α) [F.NeBot],
      ∃ U : Ultrafilter α, (U : Filter α) ≤ F) ∧
    (∀ (α : Type) (U : Ultrafilter α),
      ((∃ a : α, U = pure a) ↔ (∃ a : α, ({a} : Set α) ∈ U)) ∧
      ((∃ a : α, U = pure a) ↔ (∃ s : Set α, s.Finite ∧ s ∈ U))) ∧
    (∀ (α : Type) [Infinite α],
      ∃ U : Ultrafilter α, (U : Filter α) ≤ Filter.cofinite ∧ ∀ a : α, U ≠ pure a)
    := by
  refine ⟨fun α F _ => Ultrafilter.exists_le F, ?_, ?_⟩
  · intro α U
    have hfin : ∀ s : Set α, s.Finite → s ∈ U → ∃ a : α, U = pure a := by
      intro s hs hsU
      obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs hsU
      exact ⟨x, hx⟩
    constructor
    · constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, Ultrafilter.mem_pure.mpr rfl⟩
      · rintro ⟨a, ha⟩
        exact hfin {a} (Set.finite_singleton a) ha
    · constructor
      · rintro ⟨a, rfl⟩
        exact ⟨{a}, Set.finite_singleton a, Ultrafilter.mem_pure.mpr rfl⟩
      · rintro ⟨s, hs, hsU⟩
        exact hfin s hs hsU
  · intro α _
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter α)
    refine ⟨U, hU, ?_⟩
    rintro a rfl
    have h1 : ({a}ᶜ : Set α) ∈ (Filter.cofinite : Filter α) :=
      (Set.finite_singleton a).compl_mem_cofinite
    have h2 : ({a}ᶜ : Set α) ∈ (pure a : Ultrafilter α) := hU h1
    exact (Ultrafilter.mem_pure.mp h2) rfl

end OMA.MO226482

theorem OMA.solution : type_of% @OMA.S_mo_226482.main := by
  exact OMA.MO226482.main'
