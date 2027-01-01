import OMAStatements.S_mo_407813_c2
import Mathlib

namespace P407813
open OMA.S_mo_407813_c2
open Real Set Filter Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction

lemma pos1 {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]

lemma dartanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have h := (((hasDerivAt_id x).const_add 1).log h1.ne').sub (((hasDerivAt_id x).const_sub 1).log h2.ne')
  have h' := h.const_mul (1/2 : ℝ)
  have e : (1/2 : ℝ) * (1 / (1 + id x) - -1 / (1 - id x)) = 1 / (1 - x ^ 2) := by
    have := (pos1 hx).ne'
    have e2 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [e2]; simp only [id]; field_simp; ring
  rw [e] at h'
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩, log_div (by linarith [hy.1]) (by linarith [hy.2])]
  rfl

lemma dtanh (w : ℝ) : HasDerivAt tanh (1 - tanh w ^ 2) w := by
  have h := (hasDerivAt_sinh w).div (hasDerivAt_cosh w) (cosh_pos w).ne'
  have e : (sinh / cosh : ℝ → ℝ) = tanh := by ext; simp [tanh_eq_sinh_div_cosh]
  rw [e] at h
  refine h.congr_deriv ?_
  have := (cosh_pos w).ne'
  rw [tanh_eq_sinh_div_cosh]; field_simp

lemma dgauss (t w : ℝ) (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => √(1 - x ^ 2) * exp (-(w - artanh x) ^ 2 / (2 * t)))
      (√(1 - x ^ 2) * exp (-(w - artanh x) ^ 2 / (2 * t)) * (((w - artanh x) / t - x) / (1 - x ^ 2))) x := by
  have hp := pos1 hx
  have hs := (((hasDerivAt_id x).pow 2).const_sub 1).sqrt hp.ne'
  have he := ((((dartanh hx).const_sub w).pow 2).neg.div_const (2 * t)).exp
  refine (hs.mul he).congr_deriv ?_
  have h1 : √(1 - x ^ 2) ≠ 0 := (sqrt_pos.2 hp).ne'
  have h2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hp.le
  simp only [id, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat, mul_one]
  have h3 : √(1 - x ^ 2) / (1 - x ^ 2) = 1 / √(1 - x ^ 2) := by
    rw [div_eq_div_iff hp.ne' h1]; rw [← sq, h2]; ring
  generalize exp (-(w - artanh x) ^ 2 / (2 * t)) = E
  have h4 : √(1 - x ^ 2) * E * (((w - artanh x) / t - x) / (1 - x ^ 2)) =
      √(1 - x ^ 2) * E * ((w - artanh x) / t / (1 - x ^ 2)) - E * x * (√(1 - x ^ 2) / (1 - x ^ 2)) := by ring
  rw [h4, h3]
  field_simp
  ring

lemma dquot (t w : ℝ) (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => ((w - artanh x) / t - x) / (1 - x ^ 2))
      (((-(1 / (1 - x ^ 2)) / t - 1) * (1 - x ^ 2) - ((w - artanh x) / t - x) * (-(2 * x))) / (1 - x ^ 2) ^ 2) x := by
  have hp := pos1 hx
  have h := ((((dartanh hx).const_sub w).div_const t).sub (hasDerivAt_id x)).div
    (((hasDerivAt_id x).pow 2).const_sub 1) hp.ne'
  refine h.congr_deriv ?_
  simp

lemma pde (z : ℝ) (t : ℝ) (ht : 0 < t) : ∃ p₁ p₂ : ℝ → ℝ, ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun x => p t x z) (p₁ x) x ∧ HasDerivAt p₁ (p₂ x) x ∧
      HasDerivAt (fun s => p s x z) ((1 - x ^ 2) ^ 2 / 2 * p₂ x) t := by
  set w := artanh z with hw
  let A := (√(2 * π * t))⁻¹ * exp (-t / 2) * (1 / ((1 - z ^ 2) * √(1 - z ^ 2)))
  let G : ℝ → ℝ := fun x => √(1 - x ^ 2) * exp (-(w - artanh x) ^ 2 / (2 * t))
  let H : ℝ → ℝ := fun x => ((w - artanh x) / t - x) / (1 - x ^ 2)
  let H' : ℝ → ℝ := fun x =>
    ((-(1 / (1 - x ^ 2)) / t - 1) * (1 - x ^ 2) - ((w - artanh x) / t - x) * (-(2 * x))) / (1 - x ^ 2) ^ 2
  refine ⟨fun x => A * (G x * H x), fun x => A * ((G x * H x) * H x + G x * H' x), fun x hx => ⟨?_, ?_, ?_⟩⟩
  · refine ((dgauss t w ht hx).const_mul A).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [p, A]; rw [← hw]; ring
  · exact ((dgauss t w ht hx).mul (dquot t w ht hx)).const_mul A
  · have hp := pos1 hx
    have hpt : 0 < 2 * π * t := by positivity
    have h1 := (((hasDerivAt_id t).const_mul (2 * π)).sqrt (by simpa using hpt.ne')).inv
      (by simpa using (sqrt_pos.2 hpt).ne')
    have h2 := ((hasDerivAt_id t).neg.div_const 2).exp
    have h3 := ((hasDerivAt_const t (-(w - artanh x) ^ 2)).div ((hasDerivAt_id t).const_mul 2)
      (by simpa using ht.ne')).exp
    have h := ((h1.mul h2).mul_const (√(1 - x ^ 2) / ((1 - z ^ 2) * √(1 - z ^ 2)))).mul h3
    refine h.congr_deriv ?_
    symm
    simp only [A, G, H, H', id, Pi.mul_apply, Pi.neg_apply, Pi.inv_apply, Pi.div_apply]
    have hS : √(2 * π * t) ≠ 0 := (sqrt_pos.2 hpt).ne'
    have hS2 : √(2 * π * t) ^ 2 = 2 * π * t := sq_sqrt hpt.le
    have hinv : -(2 * π * 1 / (2 * √(2 * π * t))) / √(2 * π * t) ^ 2 = (√(2 * π * t))⁻¹ * (-1 / (2 * t)) := by
      rw [hS2]; field_simp
    rw [hinv]
    generalize exp (-(w - artanh x) ^ 2 / (2 * t)) = E
    generalize exp (-t / 2) = E'
    generalize (√(2 * π * t))⁻¹ = S
    generalize hQ : ((1 - z ^ 2) * √(1 - z ^ 2)) = Q
    generalize √(1 - x ^ 2) = R
    have hp' := hp.ne'
    have key : (1 - x ^ 2) ^ 2 / 2 * (((w - artanh x) / t - x) / (1 - x ^ 2) * (((w - artanh x) / t - x) / (1 - x ^ 2))
        + ((-(1 / (1 - x ^ 2)) / t - 1) * (1 - x ^ 2) - ((w - artanh x) / t - x) * (-(2 * x))) / (1 - x ^ 2) ^ 2)
        = -1 / (2 * t) - 1 / 2 + (w - artanh x) ^ 2 / (2 * t ^ 2) := by
      field_simp; ring
    have l : (1 - x ^ 2) ^ 2 / 2 * (S * E' * (1 / Q) * (R * E * (((w - artanh x) / t - x) / (1 - x ^ 2)) *
        (((w - artanh x) / t - x) / (1 - x ^ 2)) + R * E * (((-(1 / (1 - x ^ 2)) / t - 1) * (1 - x ^ 2) -
        ((w - artanh x) / t - x) * (-(2 * x))) / (1 - x ^ 2) ^ 2))) =
        S * E' * (1 / Q) * R * E * (-1 / (2 * t) - 1 / 2 + (w - artanh x) ^ 2 / (2 * t ^ 2)) := by
      rw [← key]; ring
    rw [l]
    have ht' := ht.ne'
    have e3 : (0 * (2 * t) - -(w - artanh x) ^ 2 * (2 * 1)) / (2 * t) ^ 2 = (w - artanh x) ^ 2 / (2 * t ^ 2) := by
      field_simp; ring
    rw [e3]
    ring

/-- gaussian density in real variables -/
noncomputable def g (t m w : ℝ) : ℝ := (√(2 * π * t))⁻¹ * exp (-(w - m) ^ 2 / (2 * t))

lemma kern {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo (-1 : ℝ) 1) (w : ℝ) :
    (1 - tanh w ^ 2) * p t x (tanh w) =
      (1 + x) / 2 * g t (artanh x + t) w + (1 - x) / 2 * g t (artanh x - t) w ∧
    tanh w * ((1 - tanh w ^ 2) * p t x (tanh w)) =
      (1 + x) / 2 * g t (artanh x + t) w - (1 - x) / 2 * g t (artanh x - t) w := by
  have hp := pos1 hx
  have hu := sqrt_pos.2 hp
  have hc := cosh_pos w
  have h1 : 1 - tanh w ^ 2 = (1 / cosh w) ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]; field_simp; linarith [cosh_sq w]
  have hE : √(1 - x ^ 2) * exp (artanh x) = 1 + x := by
    rw [← cosh_add_sinh, cosh_artanh hx, sinh_artanh hx]; field_simp
  have hE' : √(1 - x ^ 2) * exp (-artanh x) = 1 - x := by
    rw [← cosh_sub_sinh, cosh_artanh hx, sinh_artanh hx]; field_simp
  have a1 : exp (artanh x) * exp (-(w - (artanh x + t)) ^ 2 / (2 * t)) =
      exp w * (exp (-t / 2) * exp (-(w - artanh x) ^ 2 / (2 * t))) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; field_simp; ring
  have a2 : exp (-artanh x) * exp (-(w - (artanh x - t)) ^ 2 / (2 * t)) =
      exp (-w) * (exp (-t / 2) * exp (-(w - artanh x) ^ 2 / (2 * t))) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; field_simp; ring
  have b1 : (1 + x) / 2 * g t (artanh x + t) w = √(1 - x ^ 2) / 2 * (√(2 * π * t))⁻¹ *
      (exp w * (exp (-t / 2) * exp (-(w - artanh x) ^ 2 / (2 * t)))) := by
    rw [← a1, ← hE, g]; ring
  have b2 : (1 - x) / 2 * g t (artanh x - t) w = √(1 - x ^ 2) / 2 * (√(2 * π * t))⁻¹ *
      (exp (-w) * (exp (-t / 2) * exp (-(w - artanh x) ^ 2 / (2 * t)))) := by
    rw [← a2, ← hE', g]; ring
  have k : (1 - tanh w ^ 2) * p t x (tanh w) = cosh w * (√(1 - x ^ 2) * (√(2 * π * t))⁻¹ *
      (exp (-t / 2) * exp (-(w - artanh x) ^ 2 / (2 * t)))) := by
    rw [p, artanh_tanh, h1, sqrt_sq (by positivity)]
    field_simp
  rw [b1, b2, k]
  constructor
  · rw [cosh_eq]; ring
  · rw [tanh_eq_sinh_div_cosh, ← mul_assoc, div_mul_cancel₀ _ hc.ne', sinh_eq]; ring

lemma cov (F : ℝ → ℝ) : ∫ z in Ioo (-1 : ℝ) 1, F z = ∫ w, (1 - tanh w ^ 2) * F (tanh w) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := tanh) (f' := fun w => 1 - tanh w ^ 2)
    MeasurableSet.univ (fun w _ => (dtanh w).hasDerivWithinAt) tanh_injective.injOn F
  rw [tanh_bijOn.image_eq, Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul]
  rw [abs_of_pos (by linarith [tanh_sq_lt_one w])]

lemma g_eq {t : ℝ} (ht : 0 < t) (m : ℝ) : g t m = gaussianPDFReal m ⟨t, ht.le⟩ := rfl

lemma g_int {t : ℝ} (ht : 0 < t) (m : ℝ) : Integrable (g t m) := by
  rw [g_eq ht]; exact integrable_gaussianPDFReal _ _

lemma g_one {t : ℝ} (ht : 0 < t) (m : ℝ) : ∫ w, g t m w = 1 := by
  rw [g_eq ht]; exact integral_gaussianPDFReal_eq_one _ (by
    intro h; exact ht.ne' (congrArg NNReal.toReal h))

lemma ctanh : Continuous tanh := continuous_iff_continuousAt.2 fun w => (dtanh w).continuousAt

lemma g_std {t : ℝ} (ht : 0 < t) (m : ℝ) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ w, F w * g t m w = ∫ r, F (m + √t * r) ∂gaussianReal 0 1 := by
  have hv : (⟨t, ht.le⟩ : NNReal) ≠ 0 := by
    intro h; exact ht.ne' (congrArg NNReal.toReal h)
  have hm : (gaussianReal 0 1).map (fun r => m + √t * r) = gaussianReal m ⟨t, ht.le⟩ := by
    have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√t)
    have h2 := gaussianReal_map_const_add (μ := √t * 0) (v := .mk (√t ^ 2) (sq_nonneg _) * 1) m
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)] at h2
    have h3 : (m + ·) ∘ (√t * ·) = fun r => m + √t * r := rfl
    rw [h3] at h2
    rw [h2]
    congr 1
    · ring
    · ext; simp [sq_sqrt ht.le]; rfl
  have h := integral_map (μ := gaussianReal 0 1) (φ := fun r => m + √t * r) (by fun_prop)
    (f := F) hF.aestronglyMeasurable
  rw [← h, hm, integral_gaussianReal_eq_integral_smul hv, g_eq ht]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp [mul_comm])

lemma mix {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo (-1 : ℝ) 1) (f : ℝ →ᵇ ℝ) :
    ∫ z in Ioo (-1 : ℝ) 1, f z * p t x z =
        (1 + x) / 2 * ∫ r, f (tanh (artanh x + t + √t * r)) ∂gaussianReal 0 1 +
        (1 - x) / 2 * ∫ r, f (tanh (artanh x - t + √t * r)) ∂gaussianReal 0 1 := by
  have hc : Continuous fun w => f (tanh w) := f.continuous.comp ctanh
  have hi : ∀ m, Integrable fun w => f (tanh w) * g t m w := fun m =>
    (g_int ht m).bdd_mul hc.aestronglyMeasurable (c := ‖f‖) (Eventually.of_forall fun w => f.norm_coe_le_norm _)
  rw [cov, ← g_std ht _ _ hc, ← g_std ht _ _ hc, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi _).const_mul _) ((hi _).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have := (kern ht hx w).1
  simp only
  linear_combination f (tanh w) * this

lemma mass {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∫ z in Ioo (-1 : ℝ) 1, p t x z = 1 ∧ ∫ z in Ioo (-1 : ℝ) 1, z * p t x z = x := by
  constructor
  · rw [cov, integral_congr_ae (Eventually.of_forall fun w => (kern ht hx w).1),
      integral_add ((g_int ht _).const_mul _) ((g_int ht _).const_mul _), integral_const_mul, integral_const_mul,
      g_one ht, g_one ht]
    ring
  · rw [cov, integral_congr_ae (g := fun w => (1 + x) / 2 * g t (artanh x + t) w - (1 - x) / 2 * g t (artanh x - t) w)
      (Eventually.of_forall fun w => by simp only; rw [← (kern ht hx w).2]; ring),
      integral_sub ((g_int ht _).const_mul _) ((g_int ht _).const_mul _), integral_const_mul, integral_const_mul,
      g_one ht, g_one ht]
    ring

lemma dom (f : ℝ →ᵇ ℝ) (l : Filter ℝ) [l.IsCountablyGenerated] (h : ℝ → ℝ → ℝ) (hm : ∀ t, Continuous (h t)) (c : ℝ)
    (hl : ∀ r, Tendsto (fun t => h t r) l (𝓝 c)) :
    Tendsto (fun t => ∫ r, f (h t r) ∂gaussianReal 0 1) l (𝓝 (f c)) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1) (l := l)
    (F := fun t r => f (h t r)) (f := fun _ => f c) (fun _ => ‖f‖)
    (Eventually.of_forall fun t => (f.continuous.comp (hm t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun r => f.norm_coe_le_norm _)
    (integrable_const _)
    (Eventually.of_forall fun r => (f.continuous.tendsto c).comp (hl r))
  simpa using this

lemma tanh_top : Tendsto tanh atTop (𝓝 1) := by
  have h : Tendsto (fun w : ℝ => exp (-(2 * w))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have h2 := (h.const_sub 1).div (h.const_add 1) (by norm_num)
  norm_num at h2
  refine h2.congr fun w => ?_
  rw [tanh_eq]
  have : exp (-(2 * w)) = exp (-w) / exp w := by rw [← exp_sub]; congr 1; ring
  simp only [Pi.div_apply]
  rw [this]
  have := exp_pos w
  field_simp

lemma tanh_bot : Tendsto tanh atBot (𝓝 (-1)) := by
  have := (tanh_top.comp tendsto_neg_atBot_atTop).neg
  refine this.congr fun w => by simp

lemma up (y r : ℝ) : Tendsto (fun t => y + t + √t * r) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => √t * (√t + r)) atTop atTop :=
    tendsto_sqrt_atTop.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ tendsto_sqrt_atTop)
  refine (tendsto_atTop_add_const_left _ y h1).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := mul_self_sqrt ht
  linear_combination this

lemma down (y r : ℝ) : Tendsto (fun t => y - t + √t * r) atTop atBot := by
  refine (tendsto_neg_atTop_atBot.comp (up (-y) (-r))).congr fun t => ?_
  simp only [Function.comp]; ring

lemma fin {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ z in Ioo (-1 : ℝ) 1, f z * p t x z) (𝓝[>] 0) (𝓝 (f x)) ∧
      Tendsto (fun t => ∫ z in Ioo (-1 : ℝ) 1, f z * p t x z) atTop
        (𝓝 ((1 + x) / 2 * f 1 + (1 - x) / 2 * f (-1))) := by
  have c1 : ∀ t : ℝ, Continuous fun r => tanh (artanh x + t + √t * r) := fun t => ctanh.comp (by fun_prop)
  have c2 : ∀ t : ℝ, Continuous fun r => tanh (artanh x - t + √t * r) := fun t => ctanh.comp (by fun_prop)
  constructor
  · have h1 := dom f (𝓝[>] 0) _ c1 x fun r => by
      have : Continuous fun t : ℝ => tanh (artanh x + t + √t * r) := ctanh.comp (by fun_prop)
      have := this.tendsto 0
      simp only [sqrt_zero, zero_mul, add_zero, tanh_artanh hx] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := dom f (𝓝[>] 0) _ c2 x fun r => by
      have : Continuous fun t : ℝ => tanh (artanh x - t + √t * r) := ctanh.comp (by fun_prop)
      have := this.tendsto 0
      simp only [sqrt_zero, zero_mul, add_zero, sub_zero, tanh_artanh hx] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h := (h1.const_mul ((1 + x) / 2)).add (h2.const_mul ((1 - x) / 2))
    rw [show (1 + x) / 2 * f x + (1 - x) / 2 * f x = f x by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mix ht hx f).symm
  · have h1 := dom f atTop _ c1 1 fun r => tanh_top.comp (up _ r)
    have h2 := dom f atTop _ c2 (-1) fun r => tanh_bot.comp (down _ r)
    refine ((h1.const_mul ((1 + x) / 2)).add (h2.const_mul ((1 - x) / 2))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (mix ht hx f).symm

end P407813

theorem OMA.solution : type_of% @OMA.S_mo_407813_c2.main := by
  refine ⟨fun z _ t ht => P407813.pde z t ht, fun x hx t ht => ⟨fun z hz => ?_, P407813.mass ht hx⟩,
    fun x hx f => ⟨fun t ht => P407813.mix ht hx f, P407813.fin hx f⟩⟩
  have h1 := P407813.pos1 hx
  have h2 := P407813.pos1 hz
  have h3 := Real.sqrt_pos.2 h1
  have h4 := Real.sqrt_pos.2 h2
  have : 0 < 2 * Real.pi * t := by have := Real.pi_pos; positivity
  have := Real.sqrt_pos.2 this
  unfold OMA.S_mo_407813_c2.p
  positivity
