import OMAStatements.S_mo_146710
import Mathlib

open OMA.S_mo_146710 Filter MeasureTheory Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146710.main) := by
  intro hmain
  have hbound : ∀ t : ℝ, |Real.cos t * Real.sin t| ≤ 1 := by
    intro t
    rw [abs_mul]
    calc |Real.cos t| * |Real.sin t| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one t) (Real.abs_sin_le_one t) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsmall : Tendsto (fun t : ℝ => (Real.cos t * Real.sin t) * t⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    calc |Real.cos t * Real.sin t| * t⁻¹ ≤ 1 * t⁻¹ :=
          mul_le_mul_of_nonneg_right (hbound t) (inv_pos.mpr ht).le
      _ = t⁻¹ := one_mul _
  have hsmall2 : Tendsto (fun t : ℝ => Real.sin t * t⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    calc |Real.sin t| * t⁻¹ ≤ 1 * t⁻¹ :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (inv_pos.mpr ht).le
      _ = t⁻¹ := one_mul _
  have hA : Average (fun s : ℝ => -(Real.cos s ^ 2) / 2) (-1 / 4) := by
    unfold Average
    have hint : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, -(Real.cos s ^ 2) / 2)
        = -(Real.cos t * Real.sin t + t) / 4 := by
      intro t
      rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, integral_cos_sq,
        Real.sin_zero]
      ring
    have h2 : Tendsto (fun t : ℝ => -(1 / 4) * ((Real.cos t * Real.sin t) * t⁻¹) - 1 / 4) atTop
        (𝓝 (-(1 / 4) * 0 - 1 / 4)) := (hsmall.const_mul (-(1 / 4))).sub tendsto_const_nhds
    have h3 : (-(1 / 4 : ℝ) * 0 - 1 / 4) = -1 / 4 := by norm_num
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
    rw [hint t]
    field_simp
    ring
  have hB : Average (fun s : ℝ => Real.cos s) 0 := by
    unfold Average
    refine hsmall2.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
    rw [integral_cos, Real.sin_zero, sub_zero, div_eq_mul_inv]
  have hAc : Continuous (fun s : ℝ => -(Real.cos s ^ 2) / 2) :=
    ((Real.continuous_cos.pow 2).neg).div_const 2
  obtain ⟨d, hd, hall⟩ := hmain _ _ hAc Real.continuous_cos (-1 / 4) 0 hA hB (by norm_num)
  have hT := hall (d / 2) ⟨by positivity, by linarith⟩
  have hT' : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop atBot := by
    refine hT.congr (fun t => ?_)
    have hz : ∀ s : ℝ, 2 * (-(Real.cos (s / (d / 2)) ^ 2) / 2) + Real.cos (s / (d / 2)) ^ 2 = 0 :=
      fun s => by ring
    simp only [hz, intervalIntegral.integral_zero]
  exact not_tendsto_const_atBot (0 : ℝ) atTop hT'
