import OMAStatements.S_mo_89054
import Mathlib

open OMA.S_mo_89054 in
theorem OMA.solution : type_of% @OMA.S_mo_89054.main := by
  refine ⟨?_, ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨0, 1, 0, 0, by norm_num⟩, ?_⟩,
    ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨1, 1, 0, 0, by norm_num⟩, ?_⟩⟩
  · rintro A B m n ⟨x1, y1, z1, w1, rfl⟩ ⟨x2, y2, z2, w2, rfl⟩
    exact ⟨x1 * x2 - A * y1 * y2 - B * z1 * z2 - A * B * w1 * w2,
      x1 * y2 + y1 * x2 + B * (z1 * w2 - w1 * z2),
      x1 * z2 + z1 * x2 + A * (w1 * y2 - y1 * w2),
      x1 * w2 + w1 * x2 + y1 * z2 - z1 * y2, by ring⟩
  · rintro ⟨x, y, z, w, h⟩
    have hx1 : -2 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]
    have hx2 : x ≤ 2 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]
    have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w]
    have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w]
    have hz1 : -2 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w]
    have hz2 : z ≤ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w]
    have hw1 : -1 ≤ w := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hw2 : w ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;>
      exact absurd h (by decide)
  · rintro ⟨x, y, z, w, h⟩
    have hx1 : -2 ≤ x := by
      nlinarith [sq_nonneg (6 * y + x), sq_nonneg (6 * w + z), sq_nonneg z, sq_nonneg x]
    have hx2 : x ≤ 2 := by
      nlinarith [sq_nonneg (6 * y + x), sq_nonneg (6 * w + z), sq_nonneg z, sq_nonneg x]
    have hy1 : -2 ≤ y := by
      nlinarith [sq_nonneg (6 * x + y), sq_nonneg (6 * w + z), sq_nonneg z, sq_nonneg y]
    have hy2 : y ≤ 2 := by
      nlinarith [sq_nonneg (6 * x + y), sq_nonneg (6 * w + z), sq_nonneg z, sq_nonneg y]
    have hz1 : -2 ≤ z := by
      nlinarith [sq_nonneg (6 * w + z), sq_nonneg (6 * y + x), sq_nonneg x, sq_nonneg z]
    have hz2 : z ≤ 2 := by
      nlinarith [sq_nonneg (6 * w + z), sq_nonneg (6 * y + x), sq_nonneg x, sq_nonneg z]
    have hw1 : -2 ≤ w := by
      nlinarith [sq_nonneg (6 * z + w), sq_nonneg (6 * y + x), sq_nonneg x, sq_nonneg w]
    have hw2 : w ≤ 2 := by
      nlinarith [sq_nonneg (6 * z + w), sq_nonneg (6 * y + x), sq_nonneg x, sq_nonneg w]
    interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;>
      exact absurd h (by decide)
