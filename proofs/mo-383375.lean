import OMAStatements.S_mo_383375
import Mathlib

namespace OMA.MO383375

open OMA.S_mo_383375

open OMA.S_mo_383375

theorem main' : ¬ (
    ∀ (f : ℝ → ℝ),
      AnalyticOnNhd ℝ f Set.univ →
      (∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) →
      ∃ c : ℝ, ∀ x : ℝ, f x = c
   ) := by
  intro h
  obtain ⟨c, hc⟩ := h Real.sin Real.analyticOnNhd_sin ⟨1, Real.abs_sin_le_one⟩
  have h0 := hc 0
  have h1 := hc (Real.pi / 2)
  rw [Real.sin_zero] at h0
  rw [Real.sin_pi_div_two] at h1
  linarith

end OMA.MO383375

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383375.main) := by
  exact OMA.MO383375.main'
