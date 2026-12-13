import OMAStatements.S_mo_264220
import Mathlib

namespace OMA.MO264220

open OMA.S_mo_264220

open OMA.S_mo_264220

theorem main' : 
    ∀ (Λ : ℂ → ℂ) (ω : ℂ), (∃ s₀ : ℂ, Λ s₀ ≠ 0) →
      ((∀ s : ℂ, Λ s = ω * starRingEnd ℂ (Λ (1 - starRingEnd ℂ s))) → ‖ω‖ = 1) ∧
      ((∀ s : ℂ, Λ (1 - s) = ω * Λ s) → ω = 1 ∨ ω = -1)
    := by
  intro Λ ω hne
  obtain ⟨s₀, hs₀⟩ := hne
  constructor
  · intro h
    have h1 := h s₀
    have h2 := h (1 - starRingEnd ℂ s₀)
    have e : 1 - starRingEnd ℂ (1 - starRingEnd ℂ s₀) = s₀ := by
      rw [map_sub, map_one, Complex.conj_conj, sub_sub_cancel]
    rw [e] at h2
    rw [h2, map_mul, Complex.conj_conj] at h1
    have h4 : (ω * starRingEnd ℂ ω - 1) * Λ s₀ = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp h4 with h5 | h5
    · have h6 : ω * starRingEnd ℂ ω = 1 := sub_eq_zero.mp h5
      have h7 := congrArg norm h6
      rw [norm_mul, starRingEnd_apply, norm_star, norm_one] at h7
      have h8 : (‖ω‖ - 1) * (‖ω‖ + 1) = 0 := by linear_combination h7
      rcases mul_eq_zero.mp h8 with h9 | h9
      · linarith
      · linarith [norm_nonneg ω]
    · exact absurd h5 hs₀
  · intro h
    have h1 := h s₀
    have h2 := h (1 - s₀)
    rw [sub_sub_cancel, h1] at h2
    have h4 : (ω - 1) * ((ω + 1) * Λ s₀) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h4 with h5 | h5
    · left
      exact sub_eq_zero.mp h5
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · right
        exact eq_neg_of_add_eq_zero_left h6
      · exact absurd h6 hs₀

end OMA.MO264220

theorem OMA.solution : type_of% @OMA.S_mo_264220.main := by
  exact OMA.MO264220.main'
