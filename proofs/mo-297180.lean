import OMAStatements.S_mo_297180
import Mathlib

namespace OMA.MO297180

open OMA.S_mo_297180

open OMA.S_mo_297180

open Complex
open OMA.S_mo_297180
theorem main' : 
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (φ : ℂ → E) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U →
        InnerProductSpace.HarmonicOnNhd φ U ∧ ∀ z ∈ U, IsConformalAt φ z) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (z : ℂ),
        kahlerForm (dX φ z) (dY φ z) ≤ energy φ z ∧
        (kahlerForm (dX φ z) (dY φ z) = energy φ z ↔ IsComplexPoint φ z) ∧
        -energy φ z ≤ kahlerForm (dX φ z) (dY φ z) ∧
        (kahlerForm (dX φ z) (dY φ z) = -energy φ z ↔ IsAntiComplexPoint φ z)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (φ : ℂ → E) (U : Set ℂ),
        IsOpen U → IsPreconnected U → InnerProductSpace.HarmonicOnNhd φ U →
        ((∃ z₀ ∈ U, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z) →
          DifferentiableOn ℂ φ U) ∧
        ((∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ DifferentiableOn ℂ φ V) →
          DifferentiableOn ℂ φ U)) ∧
    (∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → IsPreconnected U → ContDiffOn ℝ 1 f U →
        (∀ z ∈ U, IsConformalAt f z ∧ dX f z ≠ 0) →
        DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) U) ∧
    (InnerProductSpace.HarmonicOnNhd zzbar Set.univ ∧
      ∀ z : ℂ, IsConformalAt zzbar z ∧ dX zzbar z ≠ 0 ∧
        ¬ IsComplexPoint zzbar z ∧ ¬ IsAntiComplexPoint zzbar z)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ _ φ U hU hφ
    refine ⟨fun z hz => (hφ.analyticAt (hU.mem_nhds hz)).harmonicAt, fun z hz => ?_⟩
    have hd : DifferentiableAt ℂ φ z := (hφ z hz).differentiableAt (hU.mem_nhds hz)
    have hcr : fderiv ℝ φ z I = I • fderiv ℝ φ z 1 :=
      (differentiableAt_complex_iff_differentiableAt_real.1 hd).2
    have him : (inner ℂ (fderiv ℝ φ z 1) (fderiv ℝ φ z 1)).im = 0 :=
      inner_self_im (𝕜 := ℂ) (fderiv ℝ φ z 1)
    refine ⟨?_, ?_⟩
    · show ‖fderiv ℝ φ z 1‖ = ‖fderiv ℝ φ z I‖
      rw [hcr, norm_smul, Complex.norm_I, one_mul]
    · show (inner ℂ (fderiv ℝ φ z 1) (fderiv ℝ φ z I)).re = 0
      rw [hcr, inner_smul_right, Complex.mul_re, him]
      simp
  · intro E _ _ φ z
    have hW : ∀ a b : E, ‖b - I • a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * kahlerForm a b ∧
        ‖b + I • a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * kahlerForm a b := by
      intro a b
      have hk : kahlerForm a b = RCLike.re (inner ℂ b (I • a)) :=
        inner_re_symm (𝕜 := ℂ) (I • a) b
      have hn : ‖I • a‖ = ‖a‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      refine ⟨?_, ?_⟩
      · rw [norm_sub_sq (𝕜 := ℂ) b (I • a), hn, hk]
        ring
      · rw [norm_add_sq (𝕜 := ℂ) b (I • a), hn, hk]
        ring
    obtain ⟨h1, h2⟩ := hW (dX φ z) (dY φ z)
    have e1 := sq_nonneg ‖dY φ z - I • dX φ z‖
    have e2 := sq_nonneg ‖dY φ z + I • dX φ z‖
    refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
    · unfold energy
      linarith
    · have h0 : ‖dY φ z - I • dX φ z‖ ^ 2 = 0 := by
        unfold energy at h
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))
    · have h0 : ‖dY φ z - I • dX φ z‖ ^ 2 = 0 := by
        rw [show dY φ z = I • dX φ z from h]
        simp
      unfold energy
      linarith
    · unfold energy
      linarith
    · have h0 : ‖dY φ z + I • dX φ z‖ ^ 2 = 0 := by
        unfold energy at h
        linarith
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))
    · have h0 : ‖dY φ z + I • dX φ z‖ ^ 2 = 0 := by
        rw [show dY φ z = -(I • dX φ z) from h]
        simp
      unfold energy
      linarith
  · intro E _ _ φ U hU hUc hφ
    have hd : ∀ z ∈ U, DifferentiableAt ℝ φ z := fun z hz =>
      (hφ z hz).1.differentiableAt (by norm_num)
    have hG : ∀ l : E →L[ℝ] ℝ, AnalyticOnNhd ℂ (fun w : ℂ =>
        ((l (fderiv ℝ φ w 1) : ℝ) : ℂ) - I * ((l (fderiv ℝ φ w I) : ℝ) : ℂ)) U := by
      intro l w hw
      have ha : AnalyticAt ℂ (fun z : ℂ => ((fderiv ℝ (⇑l ∘ φ) z 1 : ℝ) : ℂ) -
          I * ((fderiv ℝ (⇑l ∘ φ) z I : ℝ) : ℂ)) w := by
        open InnerProductSpace in
        exact HarmonicAt.analyticAt_complex_partial ((hφ w hw).comp_CLM l)
      refine ha.congr ?_
      filter_upwards [hU.eventually_mem hw] with w' hw'
      simp only [(l.hasFDerivAt.comp w' (hd w' hw').hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
    have key : (∃ z₀ ∈ U, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, IsComplexPoint φ z) →
        DifferentiableOn ℂ φ U := by
      rintro ⟨z₀, hz₀, hfr⟩
      have hcp : ∀ z ∈ U, fderiv ℝ φ z I = I • fderiv ℝ φ z 1 := by
        intro z hz
        refine ext_inner_left ℂ fun v => ?_
        obtain ⟨lp, hlp⟩ : ∃ l : E →L[ℝ] ℝ, ∀ x, l x = (inner ℂ v x).re :=
          ⟨Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ), fun x => by simp⟩
        obtain ⟨lq, hlq⟩ : ∃ l : E →L[ℝ] ℝ, ∀ x, l x = (inner ℂ v x).im :=
          ⟨Complex.imCLM.comp ((innerSL ℂ v).restrictScalars ℝ), fun x => by simp⟩
        have hH : AnalyticOnNhd ℂ (fun w : ℂ =>
            (((lp (fderiv ℝ φ w 1) : ℝ) : ℂ) - I * ((lp (fderiv ℝ φ w I) : ℝ) : ℂ)) -
              I * (((lq (fderiv ℝ φ w 1) : ℝ) : ℂ) - I * ((lq (fderiv ℝ φ w I) : ℝ) : ℂ))) U :=
          (hG lp).sub (analyticOnNhd_const.mul (hG lq))
        simp only [hlp, hlq] at hH
        have hz0 : ∀ w : ℂ, fderiv ℝ φ w I = I • fderiv ℝ φ w 1 →
            (((inner ℂ v (fderiv ℝ φ w 1)).re : ℂ) -
                I * ((inner ℂ v (fderiv ℝ φ w I)).re : ℂ)) -
              I * (((inner ℂ v (fderiv ℝ φ w 1)).im : ℂ) -
                I * ((inner ℂ v (fderiv ℝ φ w I)).im : ℂ)) = 0 := by
          intro w hw
          rw [hw, inner_smul_right]
          apply Complex.ext <;> simp
        have h : (((inner ℂ v (fderiv ℝ φ z 1)).re : ℂ) -
                I * ((inner ℂ v (fderiv ℝ φ z I)).re : ℂ)) -
              I * (((inner ℂ v (fderiv ℝ φ z 1)).im : ℂ) -
                I * ((inner ℂ v (fderiv ℝ φ z I)).im : ℂ)) = 0 :=
          hH.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀
            (hfr.mono fun w hw => hz0 w hw) hz
        have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        simp at hre him
        rw [inner_smul_right]
        apply Complex.ext
        · simp
          linarith
        · simp
          linarith
      exact fun z hz => (differentiableAt_complex_iff_differentiableAt_real.2
        ⟨hd z hz, hcp z hz⟩).differentiableWithinAt
    refine ⟨key, ?_⟩
    rintro ⟨V, hVo, ⟨z₀, hz₀⟩, hVU, hV⟩
    refine key ⟨z₀, hVU hz₀, Filter.Eventually.frequently ?_⟩
    refine eventually_nhdsWithin_of_eventually_nhds
      ((hVo.eventually_mem hz₀).mono fun z hz => ?_)
    exact (differentiableAt_complex_iff_differentiableAt_real.1
      ((hV z hz).differentiableAt (hVo.mem_nhds hz))).2
  · intro f U hU hUc hf hconf
    have hd : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz =>
      (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hfd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
    have hcX : ContinuousOn (fun z => fderiv ℝ f z 1) U := hfd.clm_apply continuousOn_const
    have hcY : ContinuousOn (fun z => fderiv ℝ f z I) U := hfd.clm_apply continuousOn_const
    have hpw : ∀ a b : ℂ, ‖a‖ = ‖b‖ → (inner ℂ a b).re = 0 → a ≠ 0 →
        b = I * a ∨ b = -(I * a) := by
      intro a b hn hm ha
      have hS : a.re * a.re + a.im * a.im = b.re * b.re + b.im * b.im := by
        have h := congrArg (fun t : ℝ => t ^ 2) hn
        simp only [Complex.sq_norm, Complex.normSq_apply] at h
        exact h
      have hO : a.re * b.re + a.im * b.im = 0 := by
        have h := hm
        simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
        linarith
      have hne : a.re * a.re + a.im * a.im ≠ 0 := by
        rw [← Complex.normSq_apply]
        exact fun h => ha (Complex.normSq_eq_zero.1 h)
      have e1 : b.re * b.im + a.re * a.im = 0 := by
        have h : (b.re * b.im + a.re * a.im) * (a.re * a.re + a.im * a.im) = 0 := by
          linear_combination (a.re * b.im + a.im * b.re) * hO + a.re * a.im * hS
        exact (mul_eq_zero.1 h).resolve_right hne
      have e2 : b.re * b.re - b.im * b.im + a.re * a.re - a.im * a.im = 0 := by
        have h : (b.re * b.re - b.im * b.im + a.re * a.re - a.im * a.im) *
            (a.re * a.re + a.im * a.im) = 0 := by
          linear_combination 2 * (a.re * b.re - a.im * b.im) * hO +
            (a.re * a.re - a.im * a.im) * hS
        exact (mul_eq_zero.1 h).resolve_right hne
      have hsq : b * b + a * a = 0 := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.zero_re]
          linarith
        · simp only [Complex.add_im, Complex.mul_im, Complex.zero_im]
          linarith
      have hp : (b - I * a) * (b + I * a) = 0 := by
        linear_combination (-(a * a)) * Complex.I_mul_I + hsq
      rcases mul_eq_zero.1 hp with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hpt : ∀ z ∈ U, fderiv ℝ f z I = I * fderiv ℝ f z 1 ∨
        fderiv ℝ f z I = -(I * fderiv ℝ f z 1) := fun z hz =>
      hpw _ _ (hconf z hz).1.1 (hconf z hz).1.2 (hconf z hz).2
    have hX0 : ∀ z ∈ U, fderiv ℝ f z 1 ≠ 0 := fun z hz => (hconf z hz).2
    by_cases hall : ∀ z ∈ U, fderiv ℝ f z I = I * fderiv ℝ f z 1
    · left
      exact fun z hz => (differentiableAt_complex_iff_differentiableAt_real.2
        ⟨hd z hz, hall z hz⟩).differentiableWithinAt
    · right
      obtain ⟨z₁, hz₁, hz₁n⟩ : ∃ z₁ ∈ U, fderiv ℝ f z₁ I ≠ I * fderiv ℝ f z₁ 1 := by
        by_contra hc
        exact hall fun z hz => by_contra fun h => hc ⟨z, hz, h⟩
      have hmaps : Set.MapsTo (fun z => fderiv ℝ f z I / fderiv ℝ f z 1) U
          ({I, -I} : Set ℂ) := by
        intro z hz
        rcases hpt z hz with h | h
        · refine Or.inl ?_
          show fderiv ℝ f z I / fderiv ℝ f z 1 = I
          rw [h, mul_div_assoc, div_self (hX0 z hz), mul_one]
        · refine Or.inr ?_
          show fderiv ℝ f z I / fderiv ℝ f z 1 = -I
          rw [h, neg_div, mul_div_assoc, div_self (hX0 z hz), mul_one]
      have hcs : ContinuousOn (fun z => fderiv ℝ f z I / fderiv ℝ f z 1) U :=
        hcY.div hcX hX0
      have hs1 : fderiv ℝ f z₁ I / fderiv ℝ f z₁ 1 = -I := by
        rcases hpt z₁ hz₁ with h | h
        · exact absurd h hz₁n
        · rw [h, neg_div, mul_div_assoc, div_self (hX0 z₁ hz₁), mul_one]
      have hneg : ∀ z ∈ U, fderiv ℝ f z I = -(I * fderiv ℝ f z 1) := by
        intro z hz
        have hc : fderiv ℝ f z I / fderiv ℝ f z 1 = fderiv ℝ f z₁ I / fderiv ℝ f z₁ 1 :=
          hUc.constant_of_mapsTo (Set.toFinite _).isDiscrete hcs hmaps hz hz₁
        have hb : fderiv ℝ f z I = fderiv ℝ f z I / fderiv ℝ f z 1 * fderiv ℝ f z 1 :=
          (div_mul_cancel₀ _ (hX0 z hz)).symm
        rw [hc, hs1] at hb
        rw [hb]
        ring
      intro z hz
      have hg : HasFDerivAt (fun w => (starRingEnd ℂ) (f w))
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
        Complex.conjCLE.hasFDerivAt.comp z (hd z hz).hasFDerivAt
      refine (differentiableAt_complex_iff_differentiableAt_real.2
        ⟨hg.differentiableAt, ?_⟩).differentiableWithinAt
      rw [hg.fderiv]
      simp [hneg z hz]
  · have hzz : zzbar = fun z : ℂ => z • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        (starRingEnd ℂ) z • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
      funext z
      ext i
      fin_cases i <;> simp [zzbar]
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2), ∀ z, L z = zzbar z := by
      refine ⟨((1 : ℂ →L[ℂ] ℂ).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).restrictScalars ℝ +
        (((1 : ℂ →L[ℂ] ℂ).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))).restrictScalars ℝ).comp
          (Complex.conjCLE : ℂ →L[ℝ] ℂ), fun z => ?_⟩
      rw [hzz]
      simp
    have hLf : zzbar = ⇑L := funext fun z => (hL z).symm
    have hfd : ∀ z, fderiv ℝ zzbar z = L := fun z => by
      rw [hLf]
      exact L.fderiv
    have hharm : ∀ z, InnerProductSpace.HarmonicAt zzbar z := by
      intro z
      rw [hLf]
      refine ⟨L.contDiff.contDiffAt, Filter.Eventually.of_forall fun w => ?_⟩
      have hc : fderiv ℝ (⇑L) = fun _ => L := funext fun x => L.fderiv
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        iteratedFDeriv_two_apply, hc]
    refine ⟨fun z _ => hharm z, fun z => ?_⟩
    have hX : dX zzbar z = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
      unfold dX
      rw [hfd z, hL, hzz]
      simp
    have hY : dY zzbar z = I • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
        I • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
      unfold dY
      rw [hfd z, hL, hzz]
      simp [sub_eq_add_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hX, hY]
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · unfold metric
      rw [hX, hY]
      simp [PiLp.inner_apply]
    · rw [hX]
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simp at h0
    · unfold IsComplexPoint
      rw [hX, hY]
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
      simp at h0
      exact Complex.I_ne_zero (by linear_combination (-(1 : ℂ) / 2) * h0)
    · unfold IsAntiComplexPoint
      rw [hX, hY]
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simp at h0
      exact Complex.I_ne_zero (by linear_combination ((1 : ℂ) / 2) * h0)

end OMA.MO297180

theorem OMA.solution : type_of% @OMA.S_mo_297180.main := by
  exact OMA.MO297180.main'
