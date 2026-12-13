import OMAStatements.S_mo_405567
import Mathlib

namespace OMA.MO405567

open OMA.S_mo_405567

open OMA.S_mo_405567

theorem cant (α : Type) (f : α → Set α) : {a : α | a ∉ f a} ∉ Set.range f := by
  rintro ⟨a, ha⟩
  have h : a ∈ f a ↔ a ∉ f a := by
    constructor
    · intro h1
      have h2 : a ∈ {a : α | a ∉ f a} := by
        rw [← ha]
        exact h1
      exact h2
    · intro h1
      rw [ha]
      exact h1
  by_cases h3 : a ∈ f a
  · exact (h.mp h3) h3
  · exact h3 (h.mpr h3)

theorem main' : 
    (∀ (α : Type) (f : α → Set α),
      {a : α | a ∉ f a} ∉ Set.range f) ∧
    (∀ (α : Type) (f : α → Set α), ¬ Function.Surjective f) ∧
    (∀ (α : Type), IsEmpty (α ≃ Set α)) ∧
    (∀ (α β : Type) (j : α ≃ β),
      (Function.LeftInverse (fun T : Set β => j.symm '' T) (fun S : Set α => j '' S) ∧
       Function.RightInverse (fun T : Set β => j.symm '' T) (fun S : Set α => j '' S)) ∧
      (Function.LeftInverse (Sym2.map j.symm) (Sym2.map j) ∧
       Function.RightInverse (Sym2.map j.symm) (Sym2.map j)))
    := by
  refine ⟨cant, ?_, ?_, ?_⟩
  · intro α f hf
    exact cant α f (hf _)
  · intro α
    exact ⟨fun e => cant α e (e.surjective _)⟩
  · intro α β j
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro S
      show j.symm '' (j '' S) = S
      rw [Set.image_image]
      simp
    · intro T
      show j '' (j.symm '' T) = T
      rw [Set.image_image]
      simp
    · intro s
      rw [Sym2.map_map]
      simp
    · intro s
      rw [Sym2.map_map]
      simp

end OMA.MO405567

theorem OMA.solution : type_of% @OMA.S_mo_405567.main := by
  exact OMA.MO405567.main'
