import OMAStatements.S_mo_66593
import Mathlib

namespace OMA.MO66593

open OMA.S_mo_66593

open OMA.S_mo_66593

theorem main' : 
    ∀ (α : Type*) [CompleteLattice α] (I : α → α),
      (∀ x, I x ≤ x) → Monotone I → (∀ x, I (I x) = I x) →
        {x : α | I x = x} = Set.range I ∧
        (∀ S : Set α, S ⊆ {x : α | I x = x} → sSup S ∈ {x : α | I x = x}) ∧
        ((∀ x y, I (x ⊓ y) = I x ⊓ I y) →
          ∀ x y, I x = x → I y = y → I (x ⊔ y) = x ⊔ y ∧ I (x ⊓ y) = x ⊓ y)
    := by
  intro α _ I hle hmono hidem
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · intro h
      exact ⟨x, h⟩
    · rintro ⟨y, rfl⟩
      exact hidem y
  · intro S hS
    show I (sSup S) = sSup S
    apply le_antisymm (hle _)
    apply sSup_le
    intro s hs
    have h1 : I s = s := hS hs
    have h2 : I s ≤ I (sSup S) := hmono (le_sSup hs)
    rw [h1] at h2
    exact h2
  · intro hinf x y hx hy
    constructor
    · apply le_antisymm (hle _)
      apply sup_le
      · have h2 : I x ≤ I (x ⊔ y) := hmono le_sup_left
        rw [hx] at h2
        exact h2
      · have h2 : I y ≤ I (x ⊔ y) := hmono le_sup_right
        rw [hy] at h2
        exact h2
    · rw [hinf, hx, hy]

end OMA.MO66593

theorem OMA.solution : type_of% @OMA.S_mo_66593.main := by
  exact OMA.MO66593.main'
