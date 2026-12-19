import OMAStatements.S_mo_396645
import Mathlib

namespace OMA.MO396645

open OMA.S_mo_396645

open OMA.S_mo_396645

theorem main' : 
    ∀ z : ℂ, 0 < z.im → ∀ t : ℝ, z.im ≤ ‖z - (t : ℂ)‖ ∧ z - (t : ℂ) ≠ 0
    := by
  intro z hz t
  have him : (z - (t : ℂ)).im = z.im := by simp
  refine ⟨?_, fun h => ?_⟩
  · have h1 := Complex.abs_im_le_norm (z - (t : ℂ))
    rw [him] at h1
    exact (le_abs_self _).trans h1
  · rw [h, Complex.zero_im] at him
    linarith

end OMA.MO396645

theorem OMA.solution : type_of% @OMA.S_mo_396645.main := by
  exact OMA.MO396645.main'
