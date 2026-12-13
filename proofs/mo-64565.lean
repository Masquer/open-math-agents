import OMAStatements.S_mo_64565
import Mathlib

namespace OMA.MO64565

open OMA.S_mo_64565

open OMA.S_mo_64565

theorem main' : ¬ (
    ∀ (X : Type) (A : X → Type) [∀ x, AddCommGroup (A x)]
      (S : ℕ → ∀ x : X, AddSubgroup (A x)),
      (∀ i j, i ≤ j → ∀ x, S i x ≤ S j x) →
      (∀ x (a : A x), ∃ i : ℕ, a ∈ S i x) →
      ∀ (f : ∀ x : X, A x), ∃ i : ℕ, ∀ x : X, f x ∈ S i x
   ) := by
  intro h
  have hmono : ∀ i j : ℕ, i ≤ j → ∀ x : ℕ,
      (if x ≤ i then (⊤ : AddSubgroup ℤ) else ⊥) ≤ (if x ≤ j then (⊤ : AddSubgroup ℤ) else ⊥) := by
    intro i j hij x
    by_cases hx : x ≤ i
    · rw [if_pos (le_trans hx hij)]
      exact le_top
    · rw [if_neg hx]
      exact bot_le
  have hcov : ∀ (x : ℕ) (a : ℤ), ∃ i : ℕ, a ∈ (if x ≤ i then (⊤ : AddSubgroup ℤ) else ⊥) := by
    intro x a
    refine ⟨x, ?_⟩
    rw [if_pos (le_refl x)]
    exact AddSubgroup.mem_top a
  obtain ⟨i, hi⟩ := h ℕ (fun _ => ℤ) (fun i x => if x ≤ i then (⊤ : AddSubgroup ℤ) else ⊥)
    hmono hcov (fun _ => (1 : ℤ))
  have h1 : (1 : ℤ) ∈ (if i + 1 ≤ i then (⊤ : AddSubgroup ℤ) else ⊥) := hi (i + 1)
  have hni : ¬ (i + 1 ≤ i) := by omega
  rw [if_neg hni] at h1
  exact one_ne_zero (AddSubgroup.mem_bot.mp h1)

end OMA.MO64565

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64565.main) := by
  exact OMA.MO64565.main'
