import OMAStatements.S_mo_218345
import Mathlib

open OMA.S_mo_218345 in
theorem OMA.solution : type_of% @OMA.S_mo_218345.main := by
  refine ⟨fun _ => Set.Icc (-1) 1, Real.sin, fun _ => rfl, fun t => ?_, ?_⟩
  · show HasDerivAt Real.sin (deriv Real.sin t) t ∧ deriv Real.sin t ∈ Set.Icc (-1 : ℝ) 1
    have h : deriv Real.sin t = Real.cos t := by rw [Real.deriv_sin]
    rw [h]
    exact ⟨Real.hasDerivAt_sin t, Real.neg_one_le_cos t, Real.cos_le_one t⟩
  · rintro ⟨F, hF⟩
    have h0 := hF 0
    have hp := hF Real.pi
    rw [Real.deriv_sin] at h0 hp
    rw [Real.sin_zero, Real.cos_zero] at h0
    rw [Real.sin_pi, Real.cos_pi] at hp
    linarith
