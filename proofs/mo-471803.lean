import OMAStatements.S_mo_471803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471803.main := by
  refine ⟨fun x => 1 + |x|, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have h : (1 + |x|) - (1 + |y|) = |x| - |y| := by ring
    rw [h]
    exact abs_abs_sub_abs_le_abs_sub x y
  · intro x
    have := abs_nonneg x
    linarith
  · rintro ⟨m, p, hm, hp, h⟩
    have hne : ∀ x, m x * p x ≠ 0 := by
      intro x hx
      have h1 : m x * p x * (1 + |x|) ^ 2 = 2 := h x
      rw [hx, zero_mul] at h1
      norm_num at h1
    have hq : ContDiff ℝ 1 (fun x => 2 / (m x * p x)) :=
      contDiff_const.div ((hm.of_le le_top).mul (hp.of_le le_top)) hne
    have heq : ∀ x : ℝ, 2 / (m x * p x) = (1 + |x|) ^ 2 := by
      intro x
      rw [div_eq_iff (hne x)]
      have h1 : m x * p x * (1 + |x|) ^ 2 = 2 := h x
      linarith
    have habs : (fun x : ℝ => |x|) = fun x => (2 / (m x * p x) - 1 - x ^ 2) / 2 := by
      funext x
      rw [heq x]
      have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [h2]
    have hd : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
      rw [habs]
      exact ((((hq.sub contDiff_const).sub (contDiff_id.pow 2)).div_const 2).differentiable
        one_ne_zero).differentiableAt
    exact not_differentiableAt_abs_zero hd
