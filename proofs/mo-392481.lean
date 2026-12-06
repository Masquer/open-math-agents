import OMAStatements.S_mo_392481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392481.main := by
  intro p hp hp2
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hnn : (0 : ℤ) ≤ ((p : ℤ) - 1) / 2 := by omega
  have h1' : (1 : ℤ) ≤ ((p : ℤ) - 1) / 2 := by omega
  constructor
  · refine ⟨((p : ℤ) - 1) / 2, ?_, ?_, ?_⟩
    · omega
    · exact ⟨1, by omega⟩
    · rw [abs_of_nonneg hnn, max_eq_right h1']
  · rintro m ⟨x, hx0, ⟨c, hc⟩, rfl⟩
    refine le_trans ?_ (le_max_right _ _)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact hx0 hc
    have h1 : (p : ℤ) ≤ |2 * x + 1| := by
      rw [hc, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (Int.natCast_nonneg p) (Int.one_le_abs hc0)
    have h2 : |2 * x + 1| ≤ 2 * |x| + 1 := by
      have h := abs_add_le (2 * x) 1
      rw [abs_mul, abs_one, abs_two] at h
      exact h
    omega
