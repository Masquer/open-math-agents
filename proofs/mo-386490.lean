import OMAStatements.S_mo_386490
import Mathlib

open OMA.S_mo_386490 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < 1 / p := by positivity
  have ha1 : 1 / p ≤ 1 := by
    rw [div_le_one hp0]
    exact hp.le
  have hlt : 1 / p < p := by
    have : 1 / p < 1 := by
      rw [div_lt_one hp0]
      exact hp
    linarith
  refine ⟨Measure.dirac (1 / 2 : ℝ), Measure.dirac (0 : ℝ), fun x => |x| ^ (1 / p),
    inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · have hsub : ∀ a b : ℝ, |a| ^ (1 / p) - |b| ^ (1 / p) ≤ dist a b ^ (1 / p) := by
      intro a b
      have h1 : |a| ≤ |b| + |a - b| := by
        have h := abs_add_le b (a - b)
        rwa [add_sub_cancel] at h
      have h2 : |a| ^ (1 / p) ≤ (|b| + |a - b|) ^ (1 / p) :=
        Real.rpow_le_rpow (abs_nonneg a) h1 ha0.le
      have h3 := Real.rpow_add_le_add_rpow (abs_nonneg b) (abs_nonneg (a - b)) ha0.le ha1
      rw [Real.dist_eq]
      linarith
    intro x y
    rw [abs_sub_le_iff]
    refine ⟨hsub x y, ?_⟩
    have h := hsub y x
    rwa [dist_comm] at h
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · have hγ : (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))).map Prod.fst = Measure.dirac (1 / 2 : ℝ) ∧
        (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))).map Prod.snd = Measure.dirac (0 : ℝ) :=
      ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
    have hW : WpPow p (Measure.dirac (1 / 2 : ℝ)) (Measure.dirac (0 : ℝ))
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
      unfold WpPow
      refine le_trans (iInf₂_le (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))) hγ) ?_
      rw [lintegral_dirac]
      dsimp only
      rw [Real.dist_eq, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine lt_of_le_of_lt hW ?_
    rw [integral_dirac, integral_dirac]
    have h0 : |(0 : ℝ)| ^ (1 / p) = 0 := by rw [abs_zero, Real.zero_rpow ha0.ne']
    have hhalf : |(1 / 2 : ℝ)| ^ (1 / p) = (1 / 2 : ℝ) ^ (1 / p) := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [h0, hhalf, sub_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hlt)
