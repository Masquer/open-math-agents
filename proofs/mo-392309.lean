import OMAStatements.S_mo_392309
import Mathlib

namespace OMA.MO392309

open OMA.S_mo_392309

open OMA.S_mo_392309

theorem main' : 
    ∀ (R : Type) [Ring R] (α : R) (n : ℕ),
      α ^ n = 0 →
      IsUnit (1 - α) ∧
      (1 - α) * (∑ i ∈ Finset.range n, α ^ i) = 1 ∧
      (∑ i ∈ Finset.range n, α ^ i) * (1 - α) = 1 ∧
      ∀ (M : Type) [AddCommGroup M] [Module R M] (m : M), (α ^ n) • m = 0
    := by
  intro R _ α n h
  have h1 : (1 - α) * (∑ i ∈ Finset.range n, α ^ i) = 1 := by
    rw [mul_neg_geom_sum, h, sub_zero]
  have h2 : (∑ i ∈ Finset.range n, α ^ i) * (1 - α) = 1 := by
    rw [geom_sum_mul_neg, h, sub_zero]
  refine ⟨⟨⟨1 - α, ∑ i ∈ Finset.range n, α ^ i, h1, h2⟩, rfl⟩, h1, h2, ?_⟩
  intro M _ _ m
  rw [h, zero_smul]

end OMA.MO392309

theorem OMA.solution : type_of% @OMA.S_mo_392309.main := by
  exact OMA.MO392309.main'
