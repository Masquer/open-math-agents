import OMAStatements.S_mo_413968_c2
import Mathlib

namespace W413968

open Complex OMA.S_mo_413968_c2

lemma dbar_of {f : ℂ → ℂ} {f' : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f f' z) :
    dbar f z = (f' 1 + I * f' I) / 2 := by rw [dbar, h.fderiv]

lemma del_of {f : ℂ → ℂ} {f' : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f f' z) :
    del f z = (f' 1 - I * f' I) / 2 := by rw [del, h.fderiv]

lemma dbar_add {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    dbar (fun w => f w + h w) z = dbar f z + dbar h z := by
  rw [dbar_of (f := fun w => f w + h w) (hf.hasFDerivAt.add hh.hasFDerivAt), dbar, dbar]; simp; ring

lemma del_add {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    del (fun w => f w + h w) z = del f z + del h z := by
  rw [del_of (f := fun w => f w + h w) (hf.hasFDerivAt.add hh.hasFDerivAt), del, del]; simp; ring

lemma dbar_mul {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    dbar (fun w => f w * h w) z = dbar f z * h z + f z * dbar h z := by
  rw [dbar_of (f := fun w => f w * h w) (hf.hasFDerivAt.mul hh.hasFDerivAt), dbar, dbar]; simp; ring

lemma dbar_div2 {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => f w / 2) z = dbar f z / 2 := by
  rw [show (fun w => f w / 2) = fun w => f w * (2⁻¹ : ℂ) from funext fun w => div_eq_mul_inv _ _,
    dbar_of (f := fun w => f w * (2⁻¹ : ℂ)) (hf.hasFDerivAt.mul (hasFDerivAt_const (2⁻¹ : ℂ) z)), dbar]
  simp; ring

lemma del_div2 {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    del (fun w => f w / 2) z = del f z / 2 := by
  rw [show (fun w => f w / 2) = fun w => f w * (2⁻¹ : ℂ) from funext fun w => div_eq_mul_inv _ _,
    del_of (f := fun w => f w * (2⁻¹ : ℂ)) (hf.hasFDerivAt.mul (hasFDerivAt_const (2⁻¹ : ℂ) z)), del]
  simp; ring


/-- For a real function, `∂̄` and `∂` in terms of the real derivative. -/
lemma dbar_real {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => (g w : ℂ)) z = ((fderiv ℝ g z 1 : ℂ) + I * (fderiv ℝ g z I : ℂ)) / 2 := by
  rw [dbar_of (f := fun w => (g w : ℂ)) (ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt)]; simp

lemma del_real {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    del (fun w => (g w : ℂ)) z = ((fderiv ℝ g z 1 : ℂ) - I * (fderiv ℝ g z I : ℂ)) / 2 := by
  rw [del_of (f := fun w => (g w : ℂ)) (ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt)]; simp

lemma conj_dbar_real {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    (starRingEnd ℂ) (dbar (fun w => (g w : ℂ)) z) = del (fun w => (g w : ℂ)) z := by
  rw [dbar_real hg, del_real hg]
  simp [map_div₀, Complex.conj_ofReal, map_ofNat]
  ring

lemma dbar_exp {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => (Real.exp (-g w / 2) : ℂ)) z =
      -((Real.exp (-g z / 2) : ℂ) * dbar (fun w => (g w : ℂ)) z / 2) := by
  have h1 := ((hg.hasFDerivAt.neg.const_smul (2 : ℝ)⁻¹).exp).congr_of_eventuallyEq
    (f₁ := fun w => Real.exp (-g w / 2))
    (Filter.Eventually.of_forall fun w => by simp [div_eq_inv_mul])
  rw [dbar_of (f := fun w => (Real.exp (-g w / 2) : ℂ)) (ofRealCLM.hasFDerivAt.comp z h1),
    dbar_real hg]
  simp
  ring

lemma symm_real {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (z : ℂ) :
    dbar (del (fun w => (g w : ℂ))) z = del (dbar (fun w => (g w : ℂ))) z := by
  set G : ℂ → ℂ := fun w => (g w : ℂ)
  have hG : ContDiff ℝ 2 G := ofRealCLM.contDiff.comp hg
  have hS := hG.contDiffAt.isSymmSndFDerivAt (x := z) (by simp)
  have hD1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z :=
    ((hD1.differentiable one_ne_zero) z).hasFDerivAt
  have hu : ∀ u : ℂ, HasFDerivAt (fun w => fderiv ℝ G w u)
      ((fderiv ℝ (fderiv ℝ G) z).flip u) z := by
    intro u
    have := hD.clm_apply (hasFDerivAt_const u z)
    simpa using this
  have hdb := (((hu 1).add ((hu I).const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
    (f₁ := dbar G) (Filter.Eventually.of_forall fun w => by simp [dbar, div_eq_inv_mul])
  have hde := (((hu 1).sub ((hu I).const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
    (f₁ := del G) (Filter.Eventually.of_forall fun w => by simp [del, div_eq_inv_mul])
  rw [dbar_of hde, del_of hdb]
  simp
  rw [hS 1 I]
  ring

end W413968

open Complex OMA.S_mo_413968_c2 W413968 in
theorem OMA.solution : type_of% @OMA.S_mo_413968_c2.main := by
  intro lam g a b φ α hg hφ hα h1 ψ β
  set G : ℂ → ℂ := fun w => (g w : ℂ) with hGdef
  have hgd : ∀ z, DifferentiableAt ℝ g z := fun z => (hg.differentiable (by norm_num)) z
  have hφd : ∀ z, DifferentiableAt ℝ φ z := fun z => (hφ.differentiable (by norm_num)) z
  have hαd : ∀ z, DifferentiableAt ℝ α z := fun z => (hα.differentiable (by norm_num)) z
  have hG : ContDiff ℝ 2 G := ofRealCLM.contDiff.comp hg
  have hD1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hDd : ∀ u : ℂ, ∀ z, DifferentiableAt ℝ (fun w => fderiv ℝ G w u) z := fun u z =>
    ((hD1.differentiable one_ne_zero) z).clm_apply (differentiableAt_const u)
  have hdbd : ∀ z, DifferentiableAt ℝ (dbar G) z := by
    intro z
    have e : dbar G = fun w => (fderiv ℝ G w 1 + I * fderiv ℝ G w I) * (2⁻¹ : ℂ) := by
      funext w; simp [dbar, div_eq_mul_inv]
    rw [e]; exact ((hDd 1 z).add ((hDd I z).const_mul I)).mul_const _
  have hded : ∀ z, DifferentiableAt ℝ (del G) z := by
    intro z
    have e : del G = fun w => (fderiv ℝ G w 1 - I * fderiv ℝ G w I) * (2⁻¹ : ℂ) := by
      funext w; simp [del, div_eq_mul_inv]
    rw [e]; exact ((hDd 1 z).sub ((hDd I z).const_mul I)).mul_const _
  have hEd : ∀ z, DifferentiableAt ℝ (fun w => (Real.exp (-g w / 2) : ℂ)) z := by
    intro z
    have h : DifferentiableAt ℝ (fun w => Real.exp (-g w / 2)) z := by
      have := hgd z; fun_prop
    exact ofRealCLM.differentiableAt.comp z h
  -- the norm identity
  have hnorm : ∀ z, Real.exp (g z) * ‖ψ z‖ ^ 2 = ‖φ z‖ ^ 2 := by
    intro z
    simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [show g z + ((2 : ℕ) : ℝ) * (-g z / 2) = 0 by push_cast; ring, Real.exp_zero, one_mul]
  -- the first equation
  have heq1 : ∀ z, dbar ψ z + β z * ψ z =
      (Real.exp (-g z / 2) : ℂ) * (dbar φ z + α z * φ z) := by
    intro z
    rw [show dbar ψ z = _ from dbar_mul (hEd z) (hφd z), dbar_exp (hgd z)]
    simp only [β, ψ]
    ring
  -- the curvature
  have hconj : (fun w => (starRingEnd ℂ) (β w)) =
      fun w => (starRingEnd ℂ) (α w) + del G w / 2 := by
    funext w
    simp only [β, map_add, map_div₀, map_ofNat]
    rw [conj_dbar_real (hgd w)]
  have hcurv : ∀ z, curv β z = curv α z + del (dbar G) z := by
    intro z
    have e1 : del β z = del α z + del (dbar G) z / 2 := by
      rw [show del β z = _ from del_add (f := α) (h := fun w => dbar G w / 2) (hαd z)
        (by have := hdbd z; fun_prop), del_div2 (hdbd z)]
    have e2 : dbar (fun w => (starRingEnd ℂ) (β w)) z =
        dbar (fun w => (starRingEnd ℂ) (α w)) z + dbar (del G) z / 2 := by
      rw [hconj, dbar_add (f := fun w => (starRingEnd ℂ) (α w)) (h := fun w => del G w / 2)
        (hαd z).star (by have := hded z; fun_prop), dbar_div2 (hded z)]
    rw [curv, curv, e1, e2, symm_real hg z]
    ring
  refine ⟨hnorm, ?_⟩
  have hn : ∀ z, (Real.exp (g z) : ℂ) * (‖ψ z‖ : ℂ) ^ 2 = (‖φ z‖ : ℂ) ^ 2 := by
    intro z; exact_mod_cast hnorm z
  constructor
  · intro h2 z
    have c1 := (h1 z).2
    have c2 := (h2 z).2
    rw [hcurv z, hn z, c1] at c2
    simp only [Complex.ofReal_one, one_mul] at c2
    linear_combination c2
  · intro hz z
    refine ⟨by rw [heq1 z, (h1 z).1, mul_zero], ?_⟩
    have c1 := (h1 z).2
    simp only [Complex.ofReal_one, one_mul] at c1
    rw [hcurv z, hn z, c1, hz z]
    ring
