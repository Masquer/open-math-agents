import OMAStatements.S_mo_418802_c2
import Mathlib

/-!
Proof: (1) `{A | ξ ∈ *A}` is a filter (`*` is monotone since `*A = *(A ∩ B) = *A ∩ *B` for
`A ⊆ B`), proper since `*∅ = (*univ)ᶜ = ∅`, and ultra since `*Aᶜ = (*A)ᶜ`. (2) the ultrapower
`X → X` with `*A = {f | ∀ᶠ i in U, f i ∈ A}`, `ι x` the constant map and `ξ = id`.
-/

namespace W8MO418802

open OMA.S_mo_418802_c2

lemma part1 (X S : Type) (star : Set X → Set S) (ξ : S) (h : IsStarMap star)
    (hξ : ∀ x, ξ ∉ star {x}) :
    ∃ U : Ultrafilter X, (∀ A, A ∈ U ↔ ξ ∈ star A) ∧ ∀ x, ({x} : Set X) ∉ U := by
  obtain ⟨huniv, hinter, hcompl⟩ := h
  have mono : ∀ A B : Set X, A ⊆ B → star A ⊆ star B := by
    intro A B hAB
    have : star A = star A ∩ star B := by rw [← hinter, Set.inter_eq_left.2 hAB]
    rw [this]
    exact Set.inter_subset_right
  let F : Filter X :=
    { sets := {A | ξ ∈ star A}
      univ_sets := by simp [huniv]
      sets_of_superset := fun hA hAB => mono _ _ hAB hA
      inter_sets := fun hA hB => by simp only [Set.mem_ofPred_eq, hinter]; exact ⟨hA, hB⟩ }
  have hne : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hF
    have : ξ ∈ star ∅ := by
      have : (∅ : Set X) ∈ F := hF ▸ Filter.mem_bot
      exact this
    rw [← Set.compl_univ, hcompl, huniv] at this
    exact this (Set.mem_univ ξ)
  have hc : ∀ s, sᶜ ∉ F ↔ s ∈ F := by
    intro s
    show ξ ∉ star sᶜ ↔ ξ ∈ star s
    rw [hcompl]
    simp
  refine ⟨Ultrafilter.ofComplNotMemIff F hc, fun A => Iff.rfl, fun x => hξ x⟩

lemma part2 (X : Type) (U : Ultrafilter X) (hU : ∀ x, ({x} : Set X) ∉ U) :
    ∃ (S : Type) (star : Set X → Set S) (ι : X → S) (ξ : S), IsStarMap star ∧
      (∀ A x, ι x ∈ star A ↔ x ∈ A) ∧ (∀ A, ξ ∈ star A ↔ A ∈ U) ∧ ∀ x, ξ ∉ star {x} := by
  refine ⟨X → X, fun A => {f | ∀ᶠ i in (U : Filter X), f i ∈ A}, fun x _ => x, id,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext f; simp
  · intro A B; ext f; simp [Filter.eventually_and]
  · intro A; ext f
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact Ultrafilter.eventually_not
  · intro A x
    simp
  · intro A; rfl
  · intro x
    exact hU x

end W8MO418802

theorem OMA.solution : type_of% @OMA.S_mo_418802_c2.main :=
  ⟨W8MO418802.part1, W8MO418802.part2⟩
