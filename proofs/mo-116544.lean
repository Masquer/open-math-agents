import OMAStatements.S_mo_116544
import Mathlib

namespace OMA.MO116544

open OMA.S_mo_116544

open OMA.S_mo_116544

theorem main' : 
    ∀ (φ : ℕ → ℕ → Prop),
      φ 0 1 →
      φ 1 2 →
      (∀ x y₁ y₂ : ℕ, φ x y₁ → φ x y₂ → y₁ = y₂) →
      (∀ x₁ x₂ y₁ y₂ : ℕ, φ x₁ y₁ → φ x₂ y₂ → φ (x₁ + x₂) (y₁ * y₂)) →
      (∀ x y : ℕ, φ x y ↔ y = 2 ^ x) ∧
      (∀ x₁ x₂ y₁ y₂ : ℕ, x₁ ≤ x₂ → φ x₁ y₁ → φ x₂ y₂ → y₁ ≤ y₂)
    := by
  intro φ h0 h1 huniq hadd
  have key : ∀ x : ℕ, φ x (2 ^ x) := by
    intro x
    induction x with
    | zero =>
      rw [pow_zero]
      exact h0
    | succ x ih =>
      have t := hadd x 1 (2 ^ x) 2 ih h1
      rw [← pow_succ] at t
      exact t
  have iff1 : ∀ x y : ℕ, φ x y ↔ y = 2 ^ x := by
    intro x y
    constructor
    · intro h
      exact huniq x y (2 ^ x) h (key x)
    · intro h
      rw [h]
      exact key x
  refine ⟨iff1, ?_⟩
  intro x₁ x₂ y₁ y₂ hle hy1 hy2
  rw [(iff1 x₁ y₁).mp hy1, (iff1 x₂ y₂).mp hy2]
  exact Nat.pow_le_pow_right (by omega) hle

end OMA.MO116544

theorem OMA.solution : type_of% @OMA.S_mo_116544.main := by
  exact OMA.MO116544.main'
