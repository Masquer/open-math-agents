import OMAStatements.S_oeis_a165686
import Mathlib

namespace OMA.OEISA165686

open OMA.S_oeis_a165686

open OMA.S_oeis_a165686
open PowerSeries
open scoped PowerSeries

/-- The series of the lift dimensions. -/
noncomputable def liftSeries : ℚ⟦X⟧ := mk fun k => (liftDimension k : ℚ)

theorem lift_rec (n : ℕ) :
    liftDimension n - (if 1 ≤ n then liftDimension (n - 1) else 0)
      - (if 3 ≤ n then liftDimension (n - 3) else 0)
      + (if 4 ≤ n then liftDimension (n - 4) else 0) = if n = 5 then 1 else 0 := by
  unfold liftDimension
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3 <;> split_ifs <;> omega

theorem lift_rec_q (n : ℕ) :
    (liftDimension n : ℚ) - (if 1 ≤ n then (liftDimension (n - 1) : ℚ) else 0)
      - (if 3 ≤ n then (liftDimension (n - 3) : ℚ) else 0)
      + (if 4 ≤ n then (liftDimension (n - 4) : ℚ) else 0) = if n = 5 then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (lift_rec n)
  push_cast at h
  exact h

theorem lift_mul : (1 - X) * (1 - X ^ 3) * liftSeries = (X : ℚ⟦X⟧) ^ 5 := by
  have e : (1 - X) * (1 - X ^ 3) * liftSeries
      = liftSeries - X ^ 1 * liftSeries - X ^ 3 * liftSeries + X ^ 4 * liftSeries := by ring
  rw [e]
  ext n
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_X_pow, liftSeries, coeff_mk]
  exact lift_rec_q n

theorem denom_factor : denominator =
    (1 - X) * (1 - X ^ 3) * ((1 + X) * (1 - X ^ 5) * (1 - X ^ 6)) := by
  unfold denominator; ring

theorem nonlift_eq : nonliftDimensionSeries = fullDimensionSeries - liftSeries := by
  ext n
  simp [nonliftDimensionSeries, liftSeries, coeff_mk]

theorem denom_const : constantCoeff denominator ≠ 0 := by
  simp [denominator]

theorem main' :
    denominator * nonliftDimensionSeries =
      -(X : ℚ⟦X⟧)^10 * (X^7 + X^6 - X^2 - X - 1) := by
  have hc := PowerSeries.mul_inv_cancel denominator denom_const
  have h1 : denominator * fullDimensionSeries = X ^ 5 + X ^ 6 - X ^ 11 := by
    calc denominator * fullDimensionSeries
        = (X ^ 5 + X ^ 6 - X ^ 11) * (denominator * denominator⁻¹) := by
          unfold fullDimensionSeries; ring
      _ = X ^ 5 + X ^ 6 - X ^ 11 := by rw [hc, mul_one]
  have h2 : denominator * liftSeries = (1 + X) * (1 - X ^ 5) * (1 - X ^ 6) * X ^ 5 := by
    rw [denom_factor, ← lift_mul]; ring
  rw [nonlift_eq, mul_sub, h1, h2]
  ring

end OMA.OEISA165686

theorem OMA.solution : type_of% @OMA.S_oeis_a165686.main := by
  exact OMA.OEISA165686.main'
