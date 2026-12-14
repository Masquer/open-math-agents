import OMAStatements.S_mo_59775
import Mathlib

namespace OMA.MO59775

open OMA.S_mo_59775

open OMA.S_mo_59775

theorem main' : 
    (∀ S : Set ℕ,
      ∃ (a : ℕ → Bool) (C : (n : ℕ) → (Fin n → Bool) → Bool),
        (∀ (n : ℕ) (x : Fin n → Bool), C n x = a n) ∧
        (∀ (n : ℕ) (x : Fin n → Bool), C n x = true ↔ n ∈ S)) ∧
    (∀ f : ℕ → ℕ → Bool,
      ∀ e : ℕ, ∃ n : ℕ, ¬ (f e n = true ↔ f n n = false))
    := by
  classical
  constructor
  · intro S
    refine ⟨fun n => decide (n ∈ S), fun n _ => decide (n ∈ S), fun n x => rfl, fun n x => ?_⟩
    exact decide_eq_true_iff
  · intro f e
    refine ⟨e, ?_⟩
    cases f e e <;> simp

end OMA.MO59775

theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  exact OMA.MO59775.main'
