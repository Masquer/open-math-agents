import OMAStatements.S_mo_7106
import Mathlib

namespace OMA.MO7106

open OMA.S_mo_7106

open OMA.S_mo_7106

theorem main' : 
    IsLocalHomeomorph Complex.exp ∧
    (∀ w : ℂ, ∃ (U : Set ℂ) (s : ℂ → ℂ),
      IsOpen U ∧ Complex.exp w ∈ U ∧ s (Complex.exp w) = w ∧
      (∀ z ∈ U, Complex.exp (s z) = z) ∧
      (∀ z ∈ U, HasDerivAt s z⁻¹ z ∧ z * deriv s z = 1)) ∧
    (∀ w : ℂ, ∃ w' : ℂ, w' ≠ w ∧ Complex.exp w' = Complex.exp w)
    := by
  refine ⟨IsLocalHomeomorph.mk Complex.exp fun x => ?_, fun w => ?_, fun w => ?_⟩
  · have h := (Complex.hasStrictDerivAt_exp x).hasStrictFDerivAt_equiv (Complex.exp_ne_zero x)
    exact ⟨h.toOpenPartialHomeomorph Complex.exp, h.mem_toOpenPartialHomeomorph_source, fun y _ => rfl⟩
  · have he : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    refine ⟨{z | z / Complex.exp w ∈ Complex.slitPlane}, fun z => w + Complex.log (z / Complex.exp w),
      Complex.isOpen_slitPlane.preimage (continuous_id.div_const _), ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
    · show Complex.exp w / Complex.exp w ∈ Complex.slitPlane
      rw [div_self he]
      exact Complex.one_mem_slitPlane
    · show w + Complex.log (Complex.exp w / Complex.exp w) = w
      rw [div_self he, Complex.log_one, add_zero]
    · have hz' : z / Complex.exp w ∈ Complex.slitPlane := hz
      show Complex.exp (w + Complex.log (z / Complex.exp w)) = z
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hz')]
      field_simp
    · have hz' : z / Complex.exp w ∈ Complex.slitPlane := hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact Complex.slitPlane_ne_zero hz' (zero_div _)
      have hd : HasDerivAt (fun y => w + Complex.log (y / Complex.exp w)) z⁻¹ z := by
        have h1 := (((hasDerivAt_id z).div_const (Complex.exp w)).clog hz').const_add w
        refine h1.congr_deriv ?_
        show (1 : ℂ) / Complex.exp w / (z / Complex.exp w) = z⁻¹
        field_simp
      exact ⟨hd, by rw [hd.deriv]; exact mul_inv_cancel₀ hz0⟩
  · exact ⟨w + 2 * Real.pi * Complex.I,
      fun h => Complex.two_pi_I_ne_zero (add_left_cancel (h.trans (add_zero w).symm)),
      by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩

end OMA.MO7106

theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  exact OMA.MO7106.main'
