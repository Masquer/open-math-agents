import OMAStatements.S_mo_374779
import Mathlib

namespace OMA.MO374779

open OMA.S_mo_374779

open OMA.S_mo_374779

theorem main' : 
    (∀ (α β : Type), Subnumerous α β ∧ Subnumerous β α ↔ Nonempty (α ≃ β)) ∧
    (∀ (α : Type), StrictlySubnumerous α (Set α)) ∧
    (∀ (α : Type), ¬ StrictlySubnumerous α α) ∧
    (∀ (α β : Type), StrictlySubnumerous α β → ¬ StrictlySubnumerous β α)
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β
    constructor
    · rintro ⟨⟨f⟩, ⟨g⟩⟩
      exact Function.Embedding.antisymm f g
    · rintro ⟨e⟩
      exact ⟨Nonempty.intro e.toEmbedding, Nonempty.intro e.symm.toEmbedding⟩
  · intro α
    show Nonempty (α ↪ Set α) ∧ IsEmpty (α ≃ Set α)
    refine ⟨⟨⟨fun a => {a}, Set.singleton_injective⟩⟩, ⟨fun e => ?_⟩⟩
    exact Function.cantor_surjective e e.surjective
  · rintro α ⟨_, h2⟩
    exact h2.false (Equiv.refl α)
  · rintro α β ⟨⟨f⟩, hne⟩ ⟨⟨g⟩, _⟩
    obtain ⟨e⟩ := Function.Embedding.antisymm f g
    exact hne.false e

end OMA.MO374779

theorem OMA.solution : type_of% @OMA.S_mo_374779.main := by
  exact OMA.MO374779.main'
