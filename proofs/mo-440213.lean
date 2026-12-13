import OMAStatements.S_mo_440213
import Mathlib

namespace OMA.MO440213

open OMA.S_mo_440213

open OMA.S_mo_440213

theorem main' : 
    (∀ L M : ℝ, L ≠ 0 → M ≠ 0 → P L⁻¹ M⁻¹ = P L M) ∧
    ¬ ∃ (c : ℝ) (a b : ℤ), ∀ L M : ℝ, L ≠ 0 → M ≠ 0 →
      Q L⁻¹ M⁻¹ = c * L ^ a * M ^ b * Q L M
    := by
  constructor
  · intro L M _ _
    unfold P
    rw [inv_inv, inv_inv]
    ring
  · rintro ⟨c, a, b, h⟩
    have h1 := h (-2) 1 (by norm_num) (by norm_num)
    have h2 := h 1 1 (by norm_num) (by norm_num)
    have e1 : Q ((-2 : ℝ))⁻¹ ((1 : ℝ))⁻¹ = 0 := by
      unfold Q
      norm_num
    have e2 : Q (-2 : ℝ) 1 = -3 := by
      unfold Q
      norm_num
    have e3 : Q ((1 : ℝ))⁻¹ ((1 : ℝ))⁻¹ = 3 := by
      unfold Q
      norm_num
    have e4 : Q (1 : ℝ) 1 = 3 := by
      unfold Q
      norm_num
    rw [e1, e2, one_zpow, mul_one] at h1
    rw [e3, e4, one_zpow, one_zpow, mul_one, mul_one] at h2
    have hz : ((-2 : ℝ)) ^ a ≠ 0 := zpow_ne_zero a (by norm_num)
    have hc : c * (-2 : ℝ) ^ a = 0 := by linarith
    rcases mul_eq_zero.mp hc with h3 | h3
    · rw [h3] at h2
      norm_num at h2
    · exact hz h3

end OMA.MO440213

theorem OMA.solution : type_of% @OMA.S_mo_440213.main := by
  exact OMA.MO440213.main'
