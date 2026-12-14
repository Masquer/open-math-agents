import OMAStatements.S_mo_42484
import Mathlib

namespace OMA.MO42484

open OMA.S_mo_42484

open OMA.S_mo_42484

theorem main' : 
    ∀ (R : Type) [CommRing R] (f g : ℕ → R) (n : ℕ),
      (∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0) ∧
      (∀ G : ℕ → R, (∀ k : ℕ, G (k + 1) - G k = f k) →
        G n = G 0 + ∑ k ∈ Finset.range n, f k) ∧
      (∑ k ∈ Finset.range n, f k * (g (k + 1) - g k) =
        f n * g n - f 0 * g 0 - ∑ k ∈ Finset.range n, (f (k + 1) - f k) * g (k + 1)) ∧
      (∀ G : ℕ → R, (∀ k : ℕ, G (k + 1) = G k * f k) →
        G n = G 0 * ∏ k ∈ Finset.range n, f k)
    := by
  intro R _ f g n
  refine ⟨Finset.sum_range_sub f n, ?_, ?_, ?_⟩
  · intro G hG
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linear_combination ih + hG m
  · induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination ih
  · intro G hG
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, hG m, ih]
      ring

end OMA.MO42484

theorem OMA.solution : type_of% @OMA.S_mo_42484.main := by
  exact OMA.MO42484.main'
