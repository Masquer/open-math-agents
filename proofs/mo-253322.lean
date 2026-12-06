import OMAStatements.S_mo_253322
import Mathlib

open OMA.S_mo_253322 in
theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ h hd hpos
    constructor
    · intro hc
      have hf : ∀ z, fderiv ℝ h z = 0 := by
        intro z
        ext v
        have h1 := congrArg Complex.re (hc z v)
        simp only [chernForm, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero] at h1
        have h2 : (2 * h z) ≠ 0 := by
          have := hpos z
          positivity
        have h3 := (div_eq_zero_iff.mp h1).resolve_right h2
        simpa using h3
      exact ⟨h 0, fun z => is_const_of_fderiv_eq_zero hd hf z 0⟩
    · rintro ⟨c, hc⟩ z v
      obtain rfl : h = fun _ => c := funext hc
      simp [chernForm]
  · refine ⟨fun z : ℂ => Real.exp (Complex.reCLM z), ?_, fun z => Real.exp_pos _, 0, 1, ?_⟩
    · exact Real.contDiff_exp.comp Complex.reCLM.contDiff
    · intro h0
      have hfd : HasFDerivAt (fun z : ℂ => Real.exp (Complex.reCLM z))
          (Real.exp (Complex.reCLM 0) • Complex.reCLM) 0 :=
        (Complex.reCLM.hasFDerivAt (x := 0)).exp
      have h1 := congrArg Complex.re h0
      simp only [chernForm, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero] at h1
      rw [hfd.fderiv] at h1
      simp at h1
