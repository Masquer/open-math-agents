import OMAStatements.S_mo_384363
import Mathlib

namespace OMA.MO384363

open OMA.S_mo_384363

open OMA.S_mo_384363

theorem main' : 
    ∀ (M : Type*) (m₁ m₂ : M → M → M) (e₁ e₂ : M),
      (∀ x, m₁ e₁ x = x ∧ m₁ x e₁ = x) →
      (∀ x, m₂ e₂ x = x ∧ m₂ x e₂ = x) →
      (∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) →
        e₁ = e₂ ∧ m₁ = m₂ ∧ (∀ a b, m₁ a b = m₁ b a) ∧ (∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c))
    := by
  intro M m₁ m₂ e₁ e₂ h1 h2 hd
  have he : e₁ = e₂ := by
    have h := hd e₂ e₁ e₁ e₂
    rw [(h2 e₁).1, (h2 e₁).2, (h1 e₁).1, (h1 e₂).2, (h1 e₂).1, (h2 e₂).1] at h
    exact h
  subst he
  have hm : ∀ a b, m₁ a b = m₂ a b := by
    intro a b
    have h := hd a e₁ e₁ b
    rw [(h2 a).2, (h2 b).1, (h1 a).2, (h1 b).1] at h
    exact h
  have hc : ∀ a b, m₁ a b = m₁ b a := by
    intro a b
    have h := hd e₁ a b e₁
    rw [(h2 a).1, (h2 b).2, (h1 b).1, (h1 a).2] at h
    rw [h, hm b a]
  have hassoc : ∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c) := by
    intro a b c
    have h := hd a b e₁ c
    rw [(h2 c).1, (h1 a).2] at h
    rw [hm a b, h, hm a (m₁ b c)]
  refine ⟨rfl, ?_, hc, hassoc⟩
  funext a b
  exact hm a b

end OMA.MO384363

theorem OMA.solution : type_of% @OMA.S_mo_384363.main := by
  exact OMA.MO384363.main'
