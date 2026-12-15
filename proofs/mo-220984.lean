import OMAStatements.S_mo_220984
import Mathlib

namespace OMA.MO220984

open OMA.S_mo_220984

open OMA.S_mo_220984

open CategoryTheory
theorem main' : 
    ∀ (C : Type) [Category C],
      ((∃ S : Set C, IsSkeletonSet S) ↔
        ∃ s : Quotient (isoSetoid C) → C,
          ∀ q : Quotient (isoSetoid C), Quotient.mk (isoSetoid C) (s q) = q) ∧
      (∀ S₁ S₂ : Set C, IsSkeletonSet S₁ → IsSkeletonSet S₂ →
        ∃ e : S₁ ≃ S₂, ∀ x : S₁, Nonempty ((x : C) ≅ (e x : C)))
    := by
  intro C _
  have snd : ∀ {a b : C}, (a ≅ b) → Quotient.mk (OMA.S_mo_220984.isoSetoid C) a =
      Quotient.mk (OMA.S_mo_220984.isoSetoid C) b :=
    fun e => Quotient.sound (show Nonempty (_ ≅ _) from ⟨e⟩)
  have ext : ∀ {a b : C}, Quotient.mk (OMA.S_mo_220984.isoSetoid C) a =
      Quotient.mk (OMA.S_mo_220984.isoSetoid C) b → Nonempty (a ≅ b) := fun h => Quotient.exact h
  refine ⟨⟨fun ⟨S, hS⟩ => ?_, fun ⟨s, hs⟩ => ?_⟩, fun S₁ S₂ h₁ h₂ => ?_⟩
  · obtain ⟨-, hS2⟩ := hS
    refine ⟨fun q => (hS2 q.out).choose, fun q => ?_⟩
    obtain ⟨-, ⟨e⟩⟩ := (hS2 q.out).choose_spec
    exact (snd e.symm).trans (Quotient.out_eq q)
  · refine ⟨Set.range s, And.intro ?_ fun X => ⟨s (Quotient.mk _ X), ⟨_, rfl⟩, ?_⟩⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ ⟨e⟩
      have h : q = q' := (hs q).symm.trans ((snd e).trans (hs q'))
      rw [h]
    · obtain ⟨e⟩ := ext (hs (Quotient.mk _ X))
      exact ⟨e.symm⟩
  · obtain ⟨a₁, b₁⟩ := h₁
    obtain ⟨a₂, b₂⟩ := h₂
    have f12 : ∀ x : S₁, ∃ y : S₂, Nonempty ((x : C) ≅ (y : C)) := fun x => by
      obtain ⟨y, hy, he⟩ := b₂ x
      exact ⟨⟨y, hy⟩, he⟩
    have f21 : ∀ y : S₂, ∃ x : S₁, Nonempty ((y : C) ≅ (x : C)) := fun y => by
      obtain ⟨x, hx, he⟩ := b₁ y
      exact ⟨⟨x, hx⟩, he⟩
    refine ⟨⟨fun x => (f12 x).choose, fun y => (f21 y).choose, fun x => ?_, fun y => ?_⟩,
      fun x => (f12 x).choose_spec⟩
    · obtain ⟨e₁⟩ := (f12 x).choose_spec
      obtain ⟨e₂⟩ := (f21 (f12 x).choose).choose_spec
      exact Subtype.ext (a₁ _ (f21 (f12 x).choose).choose.2 _ x.2 ⟨(e₁ ≪≫ e₂).symm⟩)
    · obtain ⟨e₁⟩ := (f21 y).choose_spec
      obtain ⟨e₂⟩ := (f12 (f21 y).choose).choose_spec
      exact Subtype.ext (a₂ _ (f12 (f21 y).choose).choose.2 _ y.2 ⟨(e₁ ≪≫ e₂).symm⟩)

end OMA.MO220984

theorem OMA.solution : type_of% @OMA.S_mo_220984.main := by
  exact OMA.MO220984.main'
