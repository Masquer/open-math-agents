import OMAStatements.S_mo_348289_c2
import Mathlib

namespace RoundCircle
open OMA.S_mo_348289_c2 MeasureTheory intervalIntegral

/-- Averaging: the mean of the curve has the same distance from all its points. -/
private lemma on_sphere {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} {γ : ℝ → E} (hL : 0 < L) (hp : Function.Periodic γ L) (hc : Continuous γ)
    (h : ∀ s t s' t', arcDist L s t = arcDist L s' t' → dist (γ s) (γ t) = dist (γ s') (γ t')) :
    ∃ c : E, ∀ t, dist (γ t) c = dist (γ 0) c := by
  set m : E := ∫ u in (0 : ℝ)..L, γ u with hm
  set c : E := L⁻¹ • m with hcdef
  have hmc : m = L • c := by rw [hcdef, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have key : ∀ s, ∫ u in (0 : ℝ)..L, ‖γ s - γ u‖ ^ 2 =
      L * ‖γ s - c‖ ^ 2 + ((∫ u in (0 : ℝ)..L, ‖γ u‖ ^ 2) - L * ‖c‖ ^ 2) := by
    intro s
    have e1 : ∀ u, ‖γ s - γ u‖ ^ 2 = (‖γ s‖ ^ 2 - 2 * inner ℝ (γ s) (γ u)) + ‖γ u‖ ^ 2 := fun u => by
      rw [norm_sub_sq_real]
    have c1 : Continuous fun u => inner ℝ (γ s) (γ u) := continuous_const.inner hc
    have c2 : Continuous fun u => ‖γ u‖ ^ 2 := (hc.norm).pow 2
    have hin : ∫ u in (0 : ℝ)..L, inner ℝ (γ s) (γ u) = inner ℝ (γ s) m :=
      (innerSL ℝ (γ s)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 L)
    have c3 : Continuous fun u => 2 * inner ℝ (γ s) (γ u) := continuous_const.mul c1
    have c4 : Continuous fun u => ‖γ s‖ ^ 2 - 2 * inner ℝ (γ s) (γ u) := continuous_const.sub c3
    simp_rw [e1]
    rw [intervalIntegral.integral_add (c4.intervalIntegrable _ _)
      (c2.intervalIntegrable _ _),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (c3.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hin, hmc, norm_sub_sq_real, inner_smul_right]
    simp only [sub_zero, smul_eq_mul]
    ring
  have const : ∀ s, ∫ u in (0 : ℝ)..L, ‖γ s - γ u‖ ^ 2 = ∫ u in (0 : ℝ)..L, ‖γ u - γ 0‖ ^ 2 := by
    intro s
    have e : ∀ u, ‖γ s - γ u‖ ^ 2 = (fun x => ‖γ x - γ 0‖ ^ 2) (s - u) := by
      intro u
      have := h s u (s - u) 0 (by simp [arcDist])
      rw [dist_eq_norm, dist_eq_norm] at this
      simp only [this]
    simp_rw [e]
    rw [intervalIntegral.integral_comp_sub_left (fun x => ‖γ x - γ 0‖ ^ 2) s]
    have hper : Function.Periodic (fun x => ‖γ x - γ 0‖ ^ 2) L := fun x => by simp only [hp x]
    have := hper.intervalIntegral_add_eq (s - L) 0
    simpa using this
  refine ⟨c, fun t => ?_⟩
  have h1 := (key t).symm.trans ((const t).trans ((const 0).symm.trans (key 0)))
  have h2 : ‖γ t - c‖ ^ 2 = ‖γ 0 - c‖ ^ 2 := by
    have : L * ‖γ t - c‖ ^ 2 = L * ‖γ 0 - c‖ ^ 2 := by linarith
    exact mul_left_cancel₀ hL.ne' this
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- A unit-speed curve on a circle moves around it at constant angular speed. -/
private lemma circ {γ : ℝ → ℂ} (hd : ContDiff ℝ 1 γ) (h1 : ∀ t, ‖deriv γ t‖ = 1) {c : ℂ} {r : ℝ}
    (hr : ∀ t, ‖γ t - c‖ = r) :
    0 < r ∧ ∃ σ : ℝ, (σ = r⁻¹ ∨ σ = -r⁻¹) ∧
      ∀ t, γ t = c + (γ 0 - c) * Complex.exp (Complex.I * ((σ * t : ℝ) : ℂ)) := by
  have hdiff : ∀ t, HasDerivAt γ (deriv γ t) t := fun t => ((hd.differentiable one_ne_zero) t).hasDerivAt
  have hcont : Continuous (deriv γ) := hd.continuous_deriv le_rfl
  have hr0 : 0 < r := by
    rcases (hr 0 ▸ norm_nonneg (γ 0 - c) : 0 ≤ r).lt_or_eq with h | h
    · exact h
    · exfalso
      have hconst : γ = fun _ => c := by
        funext t
        have := hr t
        rw [← h, norm_eq_zero, sub_eq_zero] at this
        exact this
      have := h1 0
      rw [hconst] at this
      simp at this
  refine ⟨hr0, ?_⟩
  have hns : ∀ t, (γ t - c).re * (γ t - c).re + (γ t - c).im * (γ t - c).im = r ^ 2 := fun t => by
    rw [← hr t, Complex.sq_norm, Complex.normSq_apply]
  have horth : ∀ t, (γ t - c).re * (deriv γ t).re + (γ t - c).im * (deriv γ t).im = 0 := by
    intro t
    have hz := (hdiff t).sub_const c
    have hre : HasDerivAt (fun t => (γ t - c).re) (deriv γ t).re t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz)
    have him : HasDerivAt (fun t => (γ t - c).im) (deriv γ t).im t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz)
    have h := (hre.mul hre).add (him.mul him)
    have h' := (hasDerivAt_const t (r ^ 2)).congr_of_eventuallyEq
      (f₁ := (fun t => (γ t - c).re) * (fun t => (γ t - c).re) + (fun t => (γ t - c).im) * (fun t => (γ t - c).im))
      (Filter.Eventually.of_forall hns)
    have := h.unique h'
    linarith
  let σ : ℝ → ℝ := fun t => ((γ t - c).re * (deriv γ t).im - (γ t - c).im * (deriv γ t).re) / r ^ 2
  have hγc : Continuous γ := hd.continuous
  have hσc : Continuous σ := by
    have a0 : Continuous fun t => γ t - c := hγc.sub continuous_const
    have a1 := Complex.continuous_re.comp a0
    have a2 := Complex.continuous_im.comp a0
    exact ((a1.mul (Complex.continuous_im.comp hcont)).sub (a2.mul (Complex.continuous_re.comp hcont))).div_const _
  have hunit : ∀ t, (deriv γ t).re * (deriv γ t).re + (deriv γ t).im * (deriv γ t).im = 1 := fun t => by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, h1 t, one_pow]
  have hσ2 : ∀ t, σ t ^ 2 = (r⁻¹) ^ 2 := by
    intro t
    have a := hns t
    have b := horth t
    have d := hunit t
    have : ((γ t - c).re * (deriv γ t).im - (γ t - c).im * (deriv γ t).re) ^ 2 = r ^ 2 := by
      calc _ = ((γ t - c).re * (γ t - c).re + (γ t - c).im * (γ t - c).im) *
            ((deriv γ t).re * (deriv γ t).re + (deriv γ t).im * (deriv γ t).im) -
            ((γ t - c).re * (deriv γ t).re + (γ t - c).im * (deriv γ t).im) ^ 2 := by ring
        _ = r ^ 2 := by rw [a, b, d]; ring
    simp only [σ, div_pow, this]
    field_simp
  have hσd : ∀ t, deriv γ t = Complex.I * (σ t : ℂ) * (γ t - c) := by
    intro t
    have a := hns t
    have b := horth t
    have hr2 : r ^ 2 ≠ 0 := by positivity
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, σ]
      field_simp
      rw [← a]
      linear_combination (γ t - c).re * b
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, σ]
      field_simp
      rw [← a]
      linear_combination (γ t - c).im * b
  have hconst : ∃ s : ℝ, (s = r⁻¹ ∨ s = -r⁻¹) ∧ ∀ t, σ t = s := by
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq (f := σ) (g := fun _ => r⁻¹) hσc.continuousOn
      continuousOn_const (fun t _ => hσ2 t) (fun _ => inv_ne_zero hr0.ne') with h | h
    · exact ⟨_, Or.inl rfl, fun t => h (Set.mem_univ t)⟩
    · exact ⟨_, Or.inr rfl, fun t => h (Set.mem_univ t)⟩
  obtain ⟨s, hs, hst⟩ := hconst
  refine ⟨s, hs, fun t => ?_⟩
  have hw : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (γ t - c) * Complex.exp (-(Complex.I * ((s * t : ℝ) : ℂ)))) 0 t := by
    intro t
    have e1 : HasDerivAt (fun t : ℝ => ((s * t : ℝ) : ℂ)) (s : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul s).ofReal_comp
    have e2 := ((e1.const_mul Complex.I).neg).cexp
    have := ((hdiff t).sub_const c).mul e2
    refine this.congr_deriv ?_
    rw [hσd t, hst t]
    ring
  have h0 := is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt) (fun t => (hw t).deriv) t 0
  simp only [mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [← h0, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ring

/-- The chord length of a curve moving around a circle. -/
private lemma chord {γ : ℝ → ℂ} {c : ℂ} {r σ : ℝ} (h0 : ‖γ 0 - c‖ = r) (hσ : σ = r⁻¹ ∨ σ = -r⁻¹)
    (hγ : ∀ t, γ t = c + (γ 0 - c) * Complex.exp (Complex.I * ((σ * t : ℝ) : ℂ))) (s t : ℝ) :
    dist (γ s) (γ t) = 2 * r * |Real.sin ((s - t) / (2 * r))| := by
  have e : γ s - γ t = (γ 0 - c) * (Complex.exp (Complex.I * ((σ * t : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((σ * (s - t) : ℝ) : ℂ)) - 1)) := by
    rw [hγ s, hγ t, mul_sub, ← Complex.exp_add]
    have : Complex.I * ((σ * t : ℝ) : ℂ) + Complex.I * ((σ * (s - t) : ℝ) : ℂ) = Complex.I * ((σ * s : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]; ring
  rw [dist_eq_norm, e, norm_mul, norm_mul, h0, Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal_sub_one,
    one_mul, Real.norm_eq_abs, abs_mul, abs_two]
  have : |Real.sin (σ * (s - t) / 2)| = |Real.sin ((s - t) / (2 * r))| := by
    rcases hσ with h | h
    · rw [h]; congr 2; rw [mul_comm 2 r, ← div_div]; ring
    · rw [h, ← abs_neg (Real.sin ((s - t) / (2 * r))), ← Real.sin_neg]
      congr 2; rw [mul_comm 2 r, ← div_div]; ring
  rw [this]; ring

/-- On a circle of length `L`, the sine of half the angle only depends on the arc distance. -/
private lemma sin_arc {L : ℝ} (hL : 0 < L) (x : ℝ) :
    |Real.sin (Real.pi * x / L)| = Real.sin (Real.pi * ‖(x : AddCircle L)‖ / L) := by
  have hle : ‖(x : AddCircle L)‖ ≤ L / 2 := by
    have := AddCircle.norm_le_half_period L (x := (x : AddCircle L)) hL.ne'
    rwa [abs_of_pos hL] at this
  have hnn : 0 ≤ ‖(x : AddCircle L)‖ := norm_nonneg _
  have hs : 0 ≤ Real.sin (Real.pi * ‖(x : AddCircle L)‖ / L) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ hL]
      nlinarith [Real.pi_pos]
  rw [← abs_of_nonneg hs, AddCircle.norm_eq]
  set k := round (L⁻¹ * x)
  have h1 : Real.pi * x / L = Real.pi * (x - k * L) / L + k * Real.pi := by
    field_simp; ring
  rw [h1, Real.sin_add_int_mul_pi, abs_mul]
  have h2 : |((-1 : ℝ) ^ k)| = 1 := by rw [abs_zpow]; simp
  rw [h2, one_mul]
  rcases abs_choice (x - k * L) with h | h
  · rw [h]
  · rw [h, mul_neg, neg_div, Real.sin_neg, abs_neg]

private lemma plane (L : ℝ) (γ : ℝ → ℂ) (hL : 0 < L) (hp : Function.Periodic γ L) (hd : ContDiff ℝ 1 γ)
    (h1 : ∀ t, ‖deriv γ t‖ = 1) :
    (∀ s t s' t', dist (γ s) (γ t) = dist (γ s') (γ t') ↔ arcDist L s t = arcDist L s' t') ↔
        ∃ (c : ℂ) (r : ℝ), L = 2 * Real.pi * r ∧ Set.range γ = Metric.sphere c r := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := on_sphere hL hp hd.continuous (fun s t s' t' => (h s t s' t').2)
    set r := dist (γ 0) c with hr
    have hc' : ∀ t, ‖γ t - c‖ = r := fun t => by rw [← dist_eq_norm]; exact hc t
    obtain ⟨hr0, σ, hσ, hγ⟩ := circ hd h1 hc'
    have hch := chord (hc' 0) hσ hγ
    have hpi := Real.pi_pos
    refine ⟨c, r, ?_, ?_⟩
    · have e1 : Real.sin (L / (2 * r)) = 0 := by
        have := hch L 0
        have hL0 : γ L = γ 0 := by simpa using hp 0
        rw [hL0, dist_self, sub_zero] at this
        have h3 : |Real.sin (L / (2 * r))| = 0 := by
          rcases mul_eq_zero.1 this.symm with h | h
          · linarith
          · exact h
        exact abs_eq_zero.1 h3
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 e1
      have e2 : dist (γ (2 * Real.pi * r)) (γ 0) = dist (γ 0) (γ 0) := by
        rw [hch, hch]
        have : (2 * Real.pi * r - 0) / (2 * r) = Real.pi := by field_simp; ring
        rw [this]; simp
      have e3 := (h _ _ _ _).1 e2
      simp only [arcDist, sub_zero, AddCircle.coe_zero, norm_zero, norm_eq_zero] at e3
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff L).1 e3
      rw [zsmul_eq_mul] at hm
      have hn' : L = n * (2 * Real.pi * r) := by
        have : L = (L / (2 * r)) * (2 * r) := by field_simp
        rw [this, ← hn]; ring
      have hpos : 0 < 2 * Real.pi * r := by positivity
      have hmn : (m : ℝ) * n = 1 := by
        have : (m : ℝ) * n * (2 * Real.pi * r) = 1 * (2 * Real.pi * r) := by
          rw [mul_assoc, ← hn', hm, one_mul]
        exact mul_right_cancel₀ hpos.ne' this
      have hmn' : m * n = 1 := by exact_mod_cast hmn
      have hnpos : (0 : ℝ) < n := by
        by_contra hneg
        have := mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) hpos.le
        linarith
      have hn1 : n = 1 := by
        have : 0 < n := by exact_mod_cast hnpos
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmn' with h | h <;> omega
      rw [hn1] at hn'
      simpa using hn'
    · apply Set.Subset.antisymm
      · rintro _ ⟨t, rfl⟩
        exact hc t
      · intro w hw
        have hw' : ‖w - c‖ = r := by rw [← dist_eq_norm]; exact hw
        have hne : γ 0 - c ≠ 0 := by
          rw [← norm_pos_iff, hc' 0]; exact hr0
        have hq : ‖(w - c) / (γ 0 - c)‖ = 1 := by rw [norm_div, hw', hc' 0, div_self hr0.ne']
        have hσ0 : σ ≠ 0 := by
          rcases hσ with h | h <;> rw [h]
          · exact inv_ne_zero hr0.ne'
          · exact neg_ne_zero.2 (inv_ne_zero hr0.ne')
        refine ⟨Complex.arg ((w - c) / (γ 0 - c)) / σ, ?_⟩
        rw [hγ, mul_div_cancel₀ _ hσ0]
        have := Complex.norm_mul_exp_arg_mul_I ((w - c) / (γ 0 - c))
        rw [hq, Complex.ofReal_one, one_mul, mul_comm] at this
        rw [this]
        field_simp
        ring
  · rintro ⟨c, r, hLr, hrange⟩ s t s' t'
    have hc' : ∀ t, ‖γ t - c‖ = r := fun t => by
      rw [← dist_eq_norm]
      exact (hrange ▸ Set.mem_range_self t : γ t ∈ Metric.sphere c r)
    obtain ⟨hr0, σ, hσ, hγ⟩ := circ hd h1 hc'
    have hpi := Real.pi_pos
    have hch : ∀ s t, dist (γ s) (γ t) = 2 * r * Real.sin (Real.pi * arcDist L s t / L) := by
      intro s t
      rw [chord (hc' 0) hσ hγ, arcDist, ← sin_arc hL]
      congr 3
      rw [hLr]; field_simp
    have hmem : ∀ s t, Real.pi * arcDist L s t / L ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro s t
      have h1 : 0 ≤ arcDist L s t := norm_nonneg _
      have h2 : arcDist L s t ≤ L / 2 := by
        have := AddCircle.norm_le_half_period L (x := ((s - t : ℝ) : AddCircle L)) hL.ne'
        rwa [abs_of_pos hL] at this
      have h3 : 0 ≤ Real.pi * arcDist L s t / L := by positivity
      refine ⟨by linarith, ?_⟩
      rw [div_le_iff₀ hL]
      nlinarith
    constructor
    · intro h
      rw [hch, hch] at h
      have h2 := Real.injOn_sin (hmem s t) (hmem s' t') (mul_left_cancel₀ (by positivity) h)
      field_simp at h2
      exact h2
    · intro h
      rw [hch, hch, h]

end RoundCircle

open RoundCircle in
theorem OMA.solution : type_of% @OMA.S_mo_348289_c2.main := by
  refine ⟨plane, fun n L γ hL hp hc h => ?_⟩
  obtain ⟨c, hc⟩ := on_sphere hL hp hc h
  refine ⟨c, dist (γ 0) c, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hc t
