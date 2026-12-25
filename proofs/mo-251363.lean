import OMAStatements.S_mo_251363
import Mathlib

namespace OMA.MO251363

open OMA.S_mo_251363

open OMA.S_mo_251363

theorem deriv_xOne (x : ℝ) : deriv xOne x = 0 := by
  have h : HasDerivAt xOne 0 x := hasDerivAt_const x (1 : ℝ)
  rw [h.deriv]

theorem deriv_xTwo (x : ℝ) : deriv xTwo x = 2 := by
  have h : HasDerivAt xTwo (2 * 1) x := (hasDerivAt_id x).const_mul (2 : ℝ)
  rw [h.deriv, mul_one]

theorem deriv_chosen (x : ℝ) : deriv chosen x = 0 := by
  have h : HasDerivAt chosen 0 x := hasDerivAt_const x (2 : ℝ)
  rw [h.deriv]

theorem sub_ball (y r : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (hyr : y < r) : subunitBall r y := by
  unfold subunitBall
  refine ⟨y, hy0, hyr, fun t => t, fun _ => 1, fun _ => 0, ?_, ?_, rfl, rfl, ?_⟩
  · have h : LipschitzOnWith 1 (fun t : ℝ => t) (Set.uIcc 0 y) := LipschitzWith.id.lipschitzOnWith
    exact h.absolutelyContinuousOnInterval
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine Filter.Eventually.of_forall (fun t _ => ⟨?_, ?_⟩)
    · simp [xOne]
    · norm_num

theorem not_weighted (R y : ℝ) (hy : 2 * R ^ 2 ≤ y) : ¬ weightedBall R y := by
  intro h
  unfold weightedBall at h
  obtain ⟨δ, hδ0, hδR, γ, a, hac, -, h0, h1, hae⟩ := h
  have hint := hac.integral_deriv_eq_sub
  have hb : ‖∫ x in (0 : ℝ)..1, deriv γ x‖ ≤ 2 * δ ^ 2 * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hae] with t ht hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    obtain ⟨hd, ha⟩ := ht hmem
    rw [hd, Real.norm_eq_abs, abs_mul]
    simp only [chosen]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [hint, h0, h1, Real.norm_eq_abs] at hb
  simp only [sub_zero, abs_one, mul_one] at hb
  have h2 : δ ^ 2 < R ^ 2 := by nlinarith
  have h3 : y ≤ |y| := le_abs_self y
  linarith

theorem main' : 
    conclusion
    := by
  unfold conclusion
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold xOne
    exact contDiff_const
  · unfold xTwo
    exact contDiff_const.mul contDiff_id
  · unfold chosen
    exact contDiff_const
  · intro x _
    refine ⟨fun v => ⟨v, 0, ?_⟩, fun v => ⟨v / 2, ?_⟩⟩
    · simp [xOne]
    · unfold chosen
      ring
  · intro x _
    constructor
    · unfold bracket
      rw [deriv_xTwo, deriv_xOne]
      simp [xOne, chosen]
    · unfold bracket
      ring
  · intro C ε hC hε
    have hC2 : (0 : ℝ) < 8 * C ^ 2 := mul_pos (by norm_num) (pow_pos hC 2)
    obtain ⟨m, hm, hm1, hm2, hm3⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ ε ∧ m ≤ 1 ∧ m ≤ 1 / (8 * C ^ 2) :=
      ⟨min ε (min 1 (1 / (8 * C ^ 2))), lt_min hε (lt_min one_pos (div_pos one_pos hC2)),
        min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have h8 : m * (8 * C ^ 2) ≤ 1 := (le_div_iff₀ hC2).mp hm3
    refine ⟨m / 2, m / 4, by linarith, by linarith,
      sub_ball (m / 4) (m / 2) (by linarith) (by linarith) (by linarith),
      not_weighted (C * (m / 2)) (m / 4) ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h8 hm.le]

end OMA.MO251363

theorem OMA.solution : type_of% @OMA.S_mo_251363.main := by
  exact OMA.MO251363.main'
