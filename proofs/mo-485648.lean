import OMAStatements.S_mo_485648
import Mathlib

namespace OMA.MO485648

open OMA.S_mo_485648

open OMA.S_mo_485648

theorem p1 (P : Type) [PartialOrder P] (C A : Set P) (hC : IsChain (· ≤ ·) C)
    (hA : IsAntichain (· ≤ ·) A) : (C ∩ A).Subsingleton := by
  intro x hx y hy
  by_contra hne
  rcases hC hx.1 hy.1 hne with h | h
  · exact hA hx.2 hy.2 hne h
  · exact hA hy.2 hx.2 (Ne.symm hne) h

theorem main' : 
    (∀ (P : Type) [PartialOrder P] (C A : Set P),
      IsChain (· ≤ ·) C → IsAntichain (· ≤ ·) A → (C ∩ A).Subsingleton) ∧
    (∀ (P : Type) [PartialOrder P] (k : ℕ) (C : Fin k → Set P),
      (∀ i : Fin k, IsChain (· ≤ ·) (C i)) →
      (∀ x : P, ∃ i : Fin k, x ∈ C i) →
      ∀ (A : Finset P), IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ k)
    := by
  constructor
  · intro P _ C A hC hA
    exact p1 P C A hC hA
  · intro P _ k C hC hcov A hA
    choose f hf using hcov
    have hinj : Set.InjOn f (A : Set P) := by
      intro x hx y hy hxy
      exact p1 P (C (f x)) (A : Set P) (hC (f x)) hA ⟨hf x, hx⟩ ⟨by rw [hxy]; exact hf y, hy⟩
    have h := Finset.card_le_card_of_injOn f (fun a _ => Finset.mem_univ (f a)) hinj
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h

end OMA.MO485648

theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  exact OMA.MO485648.main'
