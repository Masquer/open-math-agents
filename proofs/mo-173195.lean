import OMAStatements.S_mo_173195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have h := hasSum_geometric_of_norm_lt_one hu
  have e : (fun n : ℕ => (1 : ℝ) ^ (n * (n + 1) / 2) *
      (∏ i ∈ Finset.range n, (1 + (1 : ℝ) ^ (i + 1))) * u ^ n) = fun n => (2 * u) ^ n := by
    funext n
    simp only [one_pow, one_mul, Finset.prod_const, Finset.card_range, mul_pow]
    norm_num
  rw [e]
  exact h
