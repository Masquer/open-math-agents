import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Measure

/-!
Problem: sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H2.R1.H3.R1.H3
Quantitative finite polynomial-Gaussian approximation of scale-invariant Wigner-Husimi
observables from an exponential phase-space Husimi moment.

Reuses the bilinear Wigner L^1 continuity lemma (R1.H2.R1.H1) and Bargmann reproducing
kernel / Hermite-Gaussian overlap lemmas (R1.H2.R1.H2) proved by @knewberg, together with
the problem formulation by @vexpaer.
-/

open MeasureTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform RealInnerProductSpace
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

section WH_H1_Lipschitz
private lemma b_rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma b_coherent_normSq (xp : PhaseSpace) (t : ℝ) :
    Complex.normSq (coherent xp t) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
  unfold coherent
  simp only [map_mul, Complex.normSq_ofReal]
  have h1 : Complex.normSq (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ)) =
      Real.exp (-((t - xp.1) ^ 2)) := by
    rw [← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    congr 1
    ring
  have h2 : Complex.normSq (Complex.exp (Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [h1, h2, mul_one, ← sq, b_rpow_neg_quarter_sq]

private lemma b_coherent_continuous (xp : PhaseSpace) : Continuous (coherent xp) := by
  unfold coherent
  fun_prop

private lemma b_coherent_memLp (xp : PhaseSpace) : MemLp (coherent xp) 2 volume := by
  have hnorm : ∀ t : ℝ, ‖coherent xp t‖ ^ 2 =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, b_coherent_normSq]
  have hint_g : Integrable (fun t : ℝ => Real.exp (-((t - xp.1) ^ 2))) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq zero_lt_one
    have h1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by simpa using h0
    simpa [sub_eq_add_neg] using h1.comp_sub_right xp.1
  have hint_sq : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume := by
    simp_rw [hnorm]
    exact hint_g.const_mul _
  exact (memLp_two_iff_integrable_sq_norm (b_coherent_continuous xp).aestronglyMeasurable).2 hint_sq

private lemma b_integrable_conj_coherent_mul {f : Wavefunction} (hf : MemLp f 2 volume)
    (xp : PhaseSpace) :
    Integrable (fun t : ℝ => conj (coherent xp t) * f t) volume := by
  have hc2 : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (b_coherent_continuous xp).aestronglyMeasurable).1 (b_coherent_memLp xp)
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  refine ((hc2.add hf2).div_const 2).mono'
    ((Complex.continuous_conj.comp_aestronglyMeasurable
      (b_coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [Pi.add_apply]
  simp only [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]

private lemma b_memLp_add_left {f : Wavefunction} (hf : MemLp f 2 volume) (a : ℝ) :
    MemLp (fun y : ℝ => f (a + y)) 2 volume :=
  hf.comp_measurePreserving (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) a)

private lemma b_memLp_sub_left {f : Wavefunction} (hf : MemLp f 2 volume) (a : ℝ) :
    MemLp (fun y : ℝ => f (a - y)) 2 volume :=
  hf.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure ℝ) a)

private lemma b_norm_sq_integral_add_left (f : Wavefunction) (a : ℝ) :
    (∫ y : ℝ, ‖f (a + y)‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 :=
  integral_add_left_eq_self (fun t => ‖f t‖ ^ 2) a

private lemma b_norm_sq_integral_sub_left (f : Wavefunction) (a : ℝ) :
    (∫ y : ℝ, ‖f (a - y)‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hsub : (fun y : ℝ => ‖f (a - y)‖ ^ 2) = fun y : ℝ => ‖f (a + -y)‖ ^ 2 := by
    ext y; rw [sub_eq_add_neg]
  rw [hsub, integral_neg_eq_self (fun y : ℝ => ‖f (a + y)‖ ^ 2),
    integral_add_left_eq_self (fun t => ‖f t‖ ^ 2) a]

private lemma b_pureHusimi_continuous (f : Wavefunction) (hf : MemLp f 2 volume) :
    Continuous (pureHusimi f) := by
  unfold pureHusimi
  have hinner : Continuous (fun xp : PhaseSpace => ∫ t : ℝ, conj (coherent xp t) * f t) := by
    rw [continuous_iff_continuousAt]
    intro xp0
    have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
    have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2)) volume := by
      have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      simpa [sub_eq_add_neg] using h0.comp_sub_right xp0.1
    have hbound_int : Integrable
        (fun t : ℝ =>
          ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
            ‖f t‖ ^ 2) / 2) volume :=
      ((hg.const_mul _).add hf2).div_const 2
    have hnhds : ∀ᶠ xp : PhaseSpace in nhds xp0, |xp.1 - xp0.1| < 1 := by
      have hopen : IsOpen {xp : PhaseSpace | |xp.1 - xp0.1| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      exact hopen.mem_nhds (by simp)
    refine continuousAt_of_dominated
      (bound := fun t : ℝ =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
          ‖f t‖ ^ 2) / 2)
      ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun xp =>
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (b_coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable
    · refine hnhds.mono fun xp hxp => Filter.Eventually.of_forall fun t => ?_
      simp only [norm_mul, Complex.norm_conj]
      have hsq : ‖coherent xp t‖ ^ 2 ≤
          (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, b_coherent_normSq, mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hdx : (xp.1 - xp0.1) ^ 2 ≤ 1 := by
          have h1 : |xp.1 - xp0.1| ≤ 1 := le_of_lt hxp
          rw [← sq_abs]
          nlinarith [abs_nonneg (xp.1 - xp0.1)]
        have hsplit : (t - xp0.1) ^ 2 ≤ 2 * (t - xp.1) ^ 2 + 2 * (xp.1 - xp0.1) ^ 2 := by
          nlinarith [sq_nonneg ((t - xp.1) - (xp.1 - xp0.1))]
        nlinarith
      nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]
    · refine Filter.Eventually.of_forall fun t => ?_
      have hc : Continuous (fun xp : PhaseSpace => conj (coherent xp t) * f t) := by
        unfold coherent
        fun_prop
      exact hc.continuousAt
  exact (Complex.continuous_normSq.comp hinner).div_const _

private lemma b_pureWigner_stronglyMeasurable (f : Wavefunction) (hf : MemLp f 2 volume) :
    StronglyMeasurable (pureWigner f) := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have heq : pureWigner f = pureWigner g := by
    ext xp
    unfold pureWigner
    congr 2
    apply integral_congr_ae
    have h1 : (fun y : ℝ => f (xp.1 + y)) =ᵐ[volume] (fun y : ℝ => g (xp.1 + y)) :=
      (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.ae_eq_comp hae
    have h2 : (fun y : ℝ => f (xp.1 - y)) =ᵐ[volume] (fun y : ℝ => g (xp.1 - y)) :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
  rw [heq]
  unfold pureWigner
  have hF : StronglyMeasurable (fun xpy : PhaseSpace × ℝ =>
      conj (g (xpy.1.1 + xpy.2)) * g (xpy.1.1 - xpy.2) *
        Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by
    have h1 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ => conj (g (xpy.1.1 + xpy.2))) :=
      Complex.continuous_conj.comp_stronglyMeasurable
        (hg.comp_measurable ((measurable_fst.comp measurable_fst).add measurable_snd))
    have h2 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ => g (xpy.1.1 - xpy.2)) :=
      hg.comp_measurable ((measurable_fst.comp measurable_fst).sub measurable_snd)
    have h3 : StronglyMeasurable (fun xpy : PhaseSpace × ℝ =>
        Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by
      have hc : Continuous (fun xpy : PhaseSpace × ℝ =>
          Complex.exp (Complex.I * ((2 * xpy.1.2 * xpy.2 : ℝ) : ℂ))) := by fun_prop
      exact hc.stronglyMeasurable
    exact (h1.mul h2).mul h3
  exact (continuous_id.div_const Real.pi).comp_stronglyMeasurable
    (Complex.continuous_re.comp_stronglyMeasurable hF.integral_prod_right')

private lemma b_lintegral_add_sub_eq {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    (∫⁻ x : ℝ, ∫⁻ u : ℝ, F (x + u, x - u)) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ a : ℝ, ∫⁻ b : ℝ, F (a, b) := by
  have hstep1 : ∀ x : ℝ,
      (∫⁻ u : ℝ, F (x + u, x - u)) = ∫⁻ a : ℝ, F (a, 2 * x - a) := by
    intro x
    have heq : (fun u : ℝ => F (x + u, x - u)) = fun u : ℝ => F (x + u, 2 * x - (x + u)) := by
      ext u; congr 2; ring
    rw [heq]
    exact lintegral_add_left_eq_self (fun a => F (a, 2 * x - a)) x
  simp_rw [hstep1]
  have hm1 : AEMeasurable (Function.uncurry fun x a : ℝ => F (a, 2 * x - a)) (volume.prod volume) :=
    (hF.comp (measurable_snd.prodMk ((measurable_const.mul measurable_fst).sub measurable_snd))).aemeasurable
  rw [lintegral_lintegral_swap hm1]
  have hstep2 : ∀ a : ℝ,
      (∫⁻ x : ℝ, F (a, 2 * x - a)) = ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ b : ℝ, F (a, b) := by
    intro a
    have hm_sub : Measurable (fun y : ℝ => F (a, y - a)) :=
      hF.comp (measurable_const.prodMk (measurable_id.sub measurable_const))
    have hmap : (∫⁻ x : ℝ, F (a, 2 * x - a)) =
        ∫⁻ y : ℝ, F (a, y - a) ∂(Measure.map (2 * ·) volume) :=
      (lintegral_map hm_sub (measurable_const_mul 2)).symm
    rw [hmap, Real.map_volume_mul_left two_ne_zero, lintegral_smul_measure, smul_eq_mul,
      lintegral_sub_right_eq_self (fun b => F (a, b)) a]
  simp_rw [hstep2]
  rw [lintegral_const_mul _ (hF.lintegral_prod_right')]

private lemma b_lintegral_husimi_double_pair (u v : Wavefunction)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫⁻ xp : PhaseSpace, ∫⁻ uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2)))) =
      ENNReal.ofReal (1 / 4 : ℝ) *
        ((∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi u xp))) *
         (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi v xp)))) := by
  let q1 : ℝ × ℝ → ENNReal := fun z => ENNReal.ofReal (Real.sqrt (pureHusimi u z))
  let q2 : ℝ × ℝ → ENNReal := fun z => ENNReal.ofReal (Real.sqrt (pureHusimi v z))
  have hq1_meas : Measurable q1 :=
    (Real.continuous_sqrt.comp (b_pureHusimi_continuous u hu)).measurable.ennreal_ofReal
  have hq2_meas : Measurable q2 :=
    (Real.continuous_sqrt.comp (b_pureHusimi_continuous v hv)).measurable.ennreal_ofReal
  have hprod_eq : ∀ xp uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) =
      q1 (xp.1 + uv.1, xp.2 + uv.2) * q2 (xp.1 - uv.1, xp.2 - uv.2) := by
    intro xp uv
    exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)
  simp_rw [hprod_eq]
  have houter_meas : Measurable (fun xp : PhaseSpace => ∫⁻ uv : PhaseSpace,
      q1 (xp.1 + uv.1, xp.2 + uv.2) * q2 (xp.1 - uv.1, xp.2 - uv.2)) := by
    have h4 : Measurable (fun z : PhaseSpace × PhaseSpace =>
        q1 (z.1.1 + z.2.1, z.1.2 + z.2.2) * q2 (z.1.1 - z.2.1, z.1.2 - z.2.2)) := by
      have m1 := hq1_meas.comp (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)))
      have m2 := hq2_meas.comp (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
      exact m1.mul m2
    exact h4.lintegral_prod_right'
  change (∫⁻ xp : ℝ × ℝ, (∫⁻ uv : PhaseSpace,
      q1 (xp.1 + uv.1, xp.2 + uv.2) * q2 (xp.1 - uv.1, xp.2 - uv.2)) ∂(volume.prod volume)) = _
  rw [lintegral_prod _ houter_meas.aemeasurable]
  have hinner_prod : ∀ x p : ℝ,
      (∫⁻ uv : PhaseSpace, q1 (x + uv.1, p + uv.2) * q2 (x - uv.1, p - uv.2)) =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, q1 (x + a, p + b) * q2 (x - a, p - b) := by
    intro x p
    have hm : Measurable (fun uv : ℝ × ℝ => q1 (x + uv.1, p + uv.2) * q2 (x - uv.1, p - uv.2)) :=
      (hq1_meas.comp ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd))).mul
        (hq2_meas.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
    exact lintegral_prod _ hm.aemeasurable
  simp_rw [hinner_prod]
  have hswap_pu : ∀ x : ℝ,
      (∫⁻ p : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ, q1 (x + a, p + b) * q2 (x - a, p - b)) =
      ∫⁻ a : ℝ, ∫⁻ p : ℝ, ∫⁻ b : ℝ, q1 (x + a, p + b) * q2 (x - a, p - b) := by
    intro x
    have hm : Measurable (fun pa : ℝ × ℝ => ∫⁻ b : ℝ, q1 (x + pa.2, pa.1 + b) * q2 (x - pa.2, pa.1 - b)) := by
      have hm3 : Measurable (fun pab : (ℝ × ℝ) × ℝ =>
          q1 (x + pab.1.2, pab.1.1 + pab.2) * q2 (x - pab.1.2, pab.1.1 - pab.2)) :=
        (hq1_meas.comp ((measurable_const.add (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).add measurable_snd))).mul
        (hq2_meas.comp ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd)))
      exact hm3.lintegral_prod_right'
    exact lintegral_lintegral_swap hm.aemeasurable
  simp_rw [hswap_pu]
  have hpv_eq : ∀ x a : ℝ,
      (∫⁻ p : ℝ, ∫⁻ b : ℝ, q1 (x + a, p + b) * q2 (x - a, p - b)) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ((∫⁻ c : ℝ, q1 (x + a, c)) * (∫⁻ d : ℝ, q2 (x - a, d))) := by
    intro x a
    have hm : Measurable (fun cd : ℝ × ℝ => q1 (x + a, cd.1) * q2 (x - a, cd.2)) :=
      (hq1_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (hq2_meas.comp (measurable_const.prodMk measurable_snd))
    rw [b_lintegral_add_sub_eq hm]
    congr 1
    have hmul_inner : ∀ c : ℝ,
        (∫⁻ d : ℝ, q1 (x + a, c) * q2 (x - a, d)) = q1 (x + a, c) * ∫⁻ d : ℝ, q2 (x - a, d) :=
      fun c => lintegral_const_mul _ (hq2_meas.comp (measurable_const.prodMk measurable_id))
    simp_rw [hmul_inner]
    exact lintegral_mul_const _ (hq1_meas.comp (measurable_const.prodMk measurable_id))
  simp_rw [hpv_eq]
  have hm_int1 : Measurable (fun a : ℝ => ∫⁻ c : ℝ, q1 (a, c)) := hq1_meas.lintegral_prod_right'
  have hm_int2 : Measurable (fun a : ℝ => ∫⁻ d : ℝ, q2 (a, d)) := hq2_meas.lintegral_prod_right'
  have hpull1 : ∀ x : ℝ,
      (∫⁻ a : ℝ, ENNReal.ofReal |(2 : ℝ)⁻¹| * ((∫⁻ c : ℝ, q1 (x + a, c)) * (∫⁻ d : ℝ, q2 (x - a, d)))) =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ a : ℝ, (∫⁻ c : ℝ, q1 (x + a, c)) * (∫⁻ d : ℝ, q2 (x - a, d)) := by
    intro x
    exact lintegral_const_mul _ ((hm_int1.comp (measurable_const.add measurable_id)).mul
      (hm_int2.comp (measurable_const.sub measurable_id)))
  simp_rw [hpull1]
  have hm_xa : Measurable (fun x : ℝ => ∫⁻ a : ℝ, (∫⁻ c : ℝ, q1 (x + a, c)) * (∫⁻ d : ℝ, q2 (x - a, d))) := by
    have hm2 : Measurable (fun xa : ℝ × ℝ => (∫⁻ c : ℝ, q1 (xa.1 + xa.2, c)) * (∫⁻ d : ℝ, q2 (xa.1 - xa.2, d))) :=
      (hm_int1.comp (measurable_fst.add measurable_snd)).mul (hm_int2.comp (measurable_fst.sub measurable_snd))
    exact hm2.lintegral_prod_right'
  rw [lintegral_const_mul _ hm_xa]
  have hm_ab : Measurable (fun ab : ℝ × ℝ => (∫⁻ c : ℝ, q1 (ab.1, c)) * (∫⁻ d : ℝ, q2 (ab.2, d))) :=
    (hm_int1.comp measurable_fst).mul (hm_int2.comp measurable_snd)
  rw [b_lintegral_add_sub_eq hm_ab]
  have hfactor_ab : (∫⁻ a : ℝ, ∫⁻ b : ℝ, (∫⁻ c : ℝ, q1 (a, c)) * (∫⁻ d : ℝ, q2 (b, d))) =
      (∫⁻ xp : PhaseSpace, q1 xp) * (∫⁻ xp : PhaseSpace, q2 xp) := by
    have h1 : ∀ a : ℝ, (∫⁻ b : ℝ, (∫⁻ c : ℝ, q1 (a, c)) * (∫⁻ d : ℝ, q2 (b, d))) =
        (∫⁻ c : ℝ, q1 (a, c)) * ∫⁻ b : ℝ, ∫⁻ d : ℝ, q2 (b, d) :=
      fun a => lintegral_const_mul _ hm_int2
    simp_rw [h1]
    rw [lintegral_mul_const _ hm_int1]
    have hq1_prod : (∫⁻ xp : PhaseSpace, q1 xp) = ∫⁻ a : ℝ, ∫⁻ c : ℝ, q1 (a, c) :=
      lintegral_prod q1 hq1_meas.aemeasurable
    have hq2_prod : (∫⁻ xp : PhaseSpace, q2 xp) = ∫⁻ b : ℝ, ∫⁻ d : ℝ, q2 (b, d) :=
      lintegral_prod q2 hq2_meas.aemeasurable
    rw [hq1_prod, hq2_prod]
  rw [hfactor_ab, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  norm_num

private noncomputable def shiftCrossWigner (u v : Wavefunction) (xp : PhaseSpace) (s : ℝ) : ℂ :=
  (Real.exp (-(s ^ 2) / 4) : ℂ) * Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ)) *
    ∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))

private lemma integrable_wigner_integrand {u v : Wavefunction}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (xp : PhaseSpace) :
    Integrable (fun y : ℝ => conj (u (xp.1 + y)) * v (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume := by
  have hadd := b_memLp_add_left hu xp.1
  have hsub := b_memLp_sub_left hv xp.1
  have hu2 : Integrable (fun y : ℝ => ‖u (xp.1 + y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hadd.aestronglyMeasurable).1 hadd
  have hv2 : Integrable (fun y : ℝ => ‖v (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have hmeas : AEStronglyMeasurable (fun y : ℝ => conj (u (xp.1 + y)) * v (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hadd.aestronglyMeasurable).mul
      hsub.aestronglyMeasurable).mul (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).aestronglyMeasurable
  refine ((hu2.add hv2).div_const 2).mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [Pi.add_apply]
  simp only [norm_mul, Complex.norm_conj]
  have hp : ‖Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [hp, mul_one]
  nlinarith [sq_nonneg (‖u (xp.1 + y)‖ - ‖v (xp.1 - y)‖)]

private lemma pureWigner_sub_eq_cross (ψ φ : Wavefunction)
    (hψ : MemLp ψ 2 volume) (hφ : MemLp φ 2 volume) (xp : PhaseSpace) :
    pureWigner ψ xp - pureWigner φ xp =
      (shiftCrossWigner (fun t => ψ t - φ t) (fun t => ψ t + φ t) xp 0).re / Real.pi := by
  unfold pureWigner shiftCrossWigner
  simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, Complex.ofReal_one,
    mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, one_mul, add_zero]
  rw [← sub_div]
  congr 1
  have h1 := integrable_wigner_integrand hψ hψ xp
  have h2 := integrable_wigner_integrand hφ hφ xp
  have h3 := integrable_wigner_integrand hψ hφ xp
  have h4 := integrable_wigner_integrand hφ hψ xp
  have hsplit : (fun y : ℝ =>
      conj (ψ (xp.1 + y) - φ (xp.1 + y)) * (ψ (xp.1 - y) + φ (xp.1 - y)) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) =
      fun y : ℝ =>
        (conj (ψ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) -
         conj (φ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) +
        (conj (ψ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) -
         conj (φ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by
    ext y
    simp only [map_sub]
    ring
  have h12 : Integrable (fun y : ℝ =>
      conj (ψ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) -
      conj (φ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    h1.sub h2
  have h34 : Integrable (fun y : ℝ =>
      conj (ψ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) -
      conj (φ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    h3.sub h4
  rw [hsplit, integral_add h12 h34, integral_sub h1 h2, integral_sub h3 h4]
  simp only [Complex.add_re, Complex.sub_re]
  have hcross_conj :
      (∫ y : ℝ, conj (φ (xp.1 + y)) * ψ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) =
      conj (∫ y : ℝ, conj (ψ (xp.1 + y)) * φ (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by
    rw [← integral_conj, ← integral_neg_eq_self]
    congr 1; ext y
    simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal]
    have harg1 : xp.1 + -y = xp.1 - y := by ring
    have harg2 : xp.1 - -y = xp.1 + y := by ring
    have harg3 : Complex.I * ((2 * xp.2 * (-y) : ℝ) : ℂ) = -Complex.I * ((2 * xp.2 * y : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg1, harg2, harg3]
    ring
  rw [hcross_conj, Complex.conj_re, sub_self, add_zero]

private lemma norm_shiftCrossWigner_le (u v : Wavefunction)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (xp : PhaseSpace) (s : ℝ) :
    ‖shiftCrossWigner u v xp s‖ ≤
      (((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2)) / 2) * Real.exp (-(s ^ 2) / 4) := by
  unfold shiftCrossWigner
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hph : ‖Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [hph, mul_one]
  have hadd : MemLp (fun y : ℝ => u (xp.1 + y + s)) 2 volume := by
    have h := b_memLp_add_left hu (xp.1 + s)
    have heq : (fun y : ℝ => u (xp.1 + s + y)) = (fun y : ℝ => u (xp.1 + y + s)) := by
      ext y; congr 1; ring
    rwa [heq] at h
  have hsub := b_memLp_sub_left hv xp.1
  have hu2 : Integrable (fun y : ℝ => ‖u (xp.1 + y + s)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hadd.aestronglyMeasurable).1 hadd
  have hv2 : Integrable (fun y : ℝ => ‖v (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have hdom : Integrable (fun y : ℝ => (‖u (xp.1 + y + s)‖ ^ 2 + ‖v (xp.1 - y)‖ ^ 2) / 2) volume :=
    (hu2.add hv2).div_const 2
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => conj (u (xp.1 + y + s)) * v (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hadd.aestronglyMeasurable).mul
      hsub.aestronglyMeasurable).mul (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).aestronglyMeasurable
  have hbd : ∀ y : ℝ,
      ‖conj (u (xp.1 + y + s)) * v (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ≤
        (‖u (xp.1 + y + s)‖ ^ 2 + ‖v (xp.1 - y)‖ ^ 2) / 2 := by
    intro y
    simp only [norm_mul, Complex.norm_conj]
    have hp : ‖Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hp, mul_one]
    nlinarith [sq_nonneg (‖u (xp.1 + y + s)‖ - ‖v (xp.1 - y)‖)]
  have hint : Integrable
      (fun y : ℝ => conj (u (xp.1 + y + s)) * v (xp.1 - y) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
    hdom.mono' hmeas (Filter.Eventually.of_forall hbd)
  have hleC : ‖∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) *
      Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ≤
      ((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2)) / 2 := by
    calc
      ‖∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖
          ≤ ∫ y : ℝ, ‖conj (u (xp.1 + y + s)) * v (xp.1 - y) *
            Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (‖u (xp.1 + y + s)‖ ^ 2 + ‖v (xp.1 - y)‖ ^ 2) / 2 :=
        integral_mono hint.norm hdom hbd
      _ = ((∫ y : ℝ, ‖u (xp.1 + y + s)‖ ^ 2) + (∫ y : ℝ, ‖v (xp.1 - y)‖ ^ 2)) / 2 := by
        rw [integral_div, integral_add hu2 hv2]
      _ = ((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2)) / 2 := by
        have h1 : (∫ y : ℝ, ‖u (xp.1 + y + s)‖ ^ 2) = ∫ t : ℝ, ‖u t‖ ^ 2 := by
          have heq : (fun y : ℝ => ‖u (xp.1 + y + s)‖ ^ 2) = fun y : ℝ => ‖u ((xp.1 + s) + y)‖ ^ 2 := by
            ext y; rw [show xp.1 + y + s = (xp.1 + s) + y by ring]
          rw [heq, b_norm_sq_integral_add_left u (xp.1 + s)]
        rw [h1, b_norm_sq_integral_sub_left v xp.1]
  have hexp_pos : 0 ≤ Real.exp (-(s ^ 2) / 4) := (Real.exp_pos _).le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hleC hexp_pos

private lemma b_continuous_l2_shift_integral {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Continuous (fun s : ℝ => ∫ y : ℝ, f (y + s) * g y) := by
  rw [Metric.continuous_iff]
  intro s0 ε hε
  set t : ℝ := ε / 3
  have ht : 0 < t := by positivity
  set G2 : ℝ := ∫ y : ℝ, ‖g y‖ ^ 2
  have hG2_nn : 0 ≤ G2 := integral_nonneg fun _ => sq_nonneg _
  set r : ℝ := t / (G2 + 1)
  have hr : 0 < r := by positivity
  have hf_r : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  rcases hf_r.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hr) with
    ⟨f0, hf0_supp, hf0_err, hf0_cont, hf0_mem⟩
  have hf0_mem2 : MemLp f0 2 volume := by simpa using hf0_mem
  have hg2 : Integrable (fun y : ℝ => ‖g y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hdiff_bound : ∀ s : ℝ,
      ‖(∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y)‖ ≤ t := by
    intro s
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) s
    have hfs : MemLp (fun y : ℝ => f (y + s)) 2 volume := hf.comp_measurePreserving hmp
    have hf0s : MemLp (fun y : ℝ => f0 (y + s)) 2 volume := hf0_mem2.comp_measurePreserving hmp
    have hfs2 : Integrable (fun y : ℝ => ‖f (y + s)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hfs.aestronglyMeasurable).1 hfs
    have hf0s2 : Integrable (fun y : ℝ => ‖f0 (y + s)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf0s.aestronglyMeasurable).1 hf0s
    have hint_fg : Integrable (fun y : ℝ => f (y + s) * g y) volume := by
      refine ((hfs2.add hg2).div_const 2).mono'
        (hfs.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [Pi.add_apply]
      rw [norm_mul]
      nlinarith [sq_nonneg (‖f (y + s)‖ - ‖g y‖)]
    have hint_f0g : Integrable (fun y : ℝ => f0 (y + s) * g y) volume := by
      refine ((hf0s2.add hg2).div_const 2).mono'
        (hf0s.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [Pi.add_apply]
      rw [norm_mul]
      nlinarith [sq_nonneg (‖f0 (y + s)‖ - ‖g y‖)]
    have hsub_mem : MemLp (fun y : ℝ => f (y + s) - f0 (y + s)) 2 volume := hfs.sub hf0s
    have hsub2 : Integrable (fun y : ℝ => ‖f (y + s) - f0 (y + s)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).1 hsub_mem
    have hdom : Integrable (fun y : ℝ => (‖f (y + s) - f0 (y + s)‖ ^ 2 / r + r * ‖g y‖ ^ 2) / 2) volume :=
      ((hsub2.div_const r).add (hg2.const_mul r)).div_const 2
    have hbd : ∀ y : ℝ,
        ‖(f (y + s) - f0 (y + s)) * g y‖ ≤ (‖f (y + s) - f0 (y + s)‖ ^ 2 / r + r * ‖g y‖ ^ 2) / 2 := by
      intro y
      rw [norm_mul]
      have hsq : 0 ≤ (‖f (y + s) - f0 (y + s)‖ - r * ‖g y‖) ^ 2 := sq_nonneg _
      have hmul : 2 * r * (‖f (y + s) - f0 (y + s)‖ * ‖g y‖) ≤
          ‖f (y + s) - f0 (y + s)‖ ^ 2 + r ^ 2 * ‖g y‖ ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * r)
      have hl : 2 * r * (‖f (y + s) - f0 (y + s)‖ * ‖g y‖) / (2 * r) =
          ‖f (y + s) - f0 (y + s)‖ * ‖g y‖ := by field_simp
      have hrr : (‖f (y + s) - f0 (y + s)‖ ^ 2 + r ^ 2 * ‖g y‖ ^ 2) / (2 * r) =
          (‖f (y + s) - f0 (y + s)‖ ^ 2 / r + r * ‖g y‖ ^ 2) / 2 := by field_simp
      linarith
    have hsub_int_eq : (∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y) =
        ∫ y : ℝ, (f (y + s) - f0 (y + s)) * g y := by
      rw [← integral_sub hint_fg hint_f0g]
      congr 1; ext y; ring
    rw [hsub_int_eq]
    have hsub_err : (∫ y : ℝ, ‖f (y + s) - f0 (y + s)‖ ^ 2) ≤ r ^ 2 := by
      rw [integral_add_right_eq_self (fun y : ℝ => ‖f y - f0 y‖ ^ 2) s]
      simpa [Real.rpow_two] using hf0_err
    calc
      ‖∫ y : ℝ, (f (y + s) - f0 (y + s)) * g y‖
          ≤ ∫ y : ℝ, ‖(f (y + s) - f0 (y + s)) * g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (‖f (y + s) - f0 (y + s)‖ ^ 2 / r + r * ‖g y‖ ^ 2) / 2 :=
        integral_mono (hint_fg.sub hint_f0g |>.congr (Filter.Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply]; ring)).norm hdom hbd
      _ = ((∫ y : ℝ, ‖f (y + s) - f0 (y + s)‖ ^ 2) / r + r * G2) / 2 := by
        rw [integral_div, integral_add (hsub2.div_const r) (hg2.const_mul r), integral_div, integral_const_mul]
      _ ≤ (r ^ 2 / r + r * G2) / 2 := by gcongr
      _ = t / 2 := by
        dsimp only [r]
        have hG1 : G2 + 1 ≠ 0 := by linarith
        field_simp
        ring
      _ ≤ t := by linarith
  have hf0_cont_int : ContinuousAt (fun s : ℝ => ∫ y : ℝ, f0 (y + s) * g y) s0 := by
    rcases hf0_supp.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    rcases hf0_cont.bounded_above_of_compact_support hf0_supp with ⟨M, hM⟩
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (f0 0)) (hM 0)
    set K : Set ℝ := Set.Icc (-(|R| + |s0| + 1)) (|R| + |s0| + 1)
    have hK_meas : MeasurableSet K := measurableSet_Icc
    have hdom_K : Integrable (K.indicator fun y : ℝ => M * ((1 + ‖g y‖ ^ 2) / 2)) volume := by
      have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K volume :=
        integrableOn_const (by simp [K])
      have h2 : IntegrableOn (fun y : ℝ => ‖g y‖ ^ 2) K volume := hg2.integrableOn
      have h3 : IntegrableOn (fun y : ℝ => M * ((1 + ‖g y‖ ^ 2) / 2)) K volume :=
        ((h1.add h2).div_const 2).const_mul M
      exact (integrable_indicator_iff hK_meas).2 h3
    have hnhds : ∀ᶠ s : ℝ in nhds s0, |s - s0| < 1 := by
      have hopen : IsOpen {s : ℝ | |s - s0| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      exact hopen.mem_nhds (by simp)
    refine continuousAt_of_dominated (bound := K.indicator fun y : ℝ => M * ((1 + ‖g y‖ ^ 2) / 2)) ?_ ?_ hdom_K ?_
    · exact Filter.Eventually.of_forall fun s =>
        (hf0_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · refine hnhds.mono fun s hs => Filter.Eventually.of_forall fun y => ?_
      by_cases hy : y + s ∈ tsupport f0
      · have hyR : |y + s| ≤ |R| := by
          have hmem := hR hy
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
          exact hmem.trans (le_abs_self R)
        have hyK : y ∈ K := by
          have hys : |y| ≤ |R| + |s0| + 1 := by
            have htri1 : |y| = |(y + s) - s| := by congr 1; ring
            have htri2 : |s| = |(s - s0) + s0| := by congr 1; ring
            have h1 : |y| ≤ |y + s| + |s| := by rw [htri1]; exact abs_sub _ _
            have h2 : |s| ≤ |s - s0| + |s0| := by rw [htri2]; exact abs_add_le _ _
            linarith
          exact abs_le.mp hys
        rw [Set.indicator_of_mem hyK, norm_mul]
        have hgy : ‖g y‖ ≤ (1 + ‖g y‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖g y‖ - 1)]
        exact mul_le_mul (hM (y + s)) hgy (norm_nonneg _) hM0
      · have hf0z : f0 (y + s) = 0 := image_eq_zero_of_notMem_tsupport hy
        rw [hf0z, zero_mul, norm_zero]
        exact Set.indicator_nonneg (fun z _ => mul_nonneg hM0 (by positivity)) y
    · exact Filter.Eventually.of_forall fun y =>
        ((hf0_cont.comp (continuous_const.add continuous_id)).mul continuous_const).continuousAt
  rcases Metric.continuousAt_iff.mp hf0_cont_int t ht with ⟨δ, hδ, hδ_prop⟩
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [dist_eq_norm]
  have h1 := hdiff_bound s
  have h2 := hdiff_bound s0
  have h3 : ‖(∫ y : ℝ, f0 (y + s) * g y) - (∫ y : ℝ, f0 (y + s0) * g y)‖ < t := by
    simpa [dist_eq_norm] using hδ_prop hs
  have htri :
      (∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f (y + s0) * g y) =
      ((∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y)) +
      ((∫ y : ℝ, f0 (y + s) * g y) - (∫ y : ℝ, f0 (y + s0) * g y)) -
      ((∫ y : ℝ, f (y + s0) * g y) - (∫ y : ℝ, f0 (y + s0) * g y)) := by ring
  rw [htri]
  have hb := norm_sub_le
    (((∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y)) +
      ((∫ y : ℝ, f0 (y + s) * g y) - (∫ y : ℝ, f0 (y + s0) * g y)))
    ((∫ y : ℝ, f (y + s0) * g y) - (∫ y : ℝ, f0 (y + s0) * g y))
  have hb2 := norm_add_le
    ((∫ y : ℝ, f (y + s) * g y) - (∫ y : ℝ, f0 (y + s) * g y))
    ((∫ y : ℝ, f0 (y + s) * g y) - (∫ y : ℝ, f0 (y + s0) * g y))
  have h3t : 3 * t = ε := by dsimp only [t]; ring
  linarith

private lemma shiftCrossWigner_continuous (u v : Wavefunction)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (xp : PhaseSpace) :
    Continuous (shiftCrossWigner u v xp) := by
  unfold shiftCrossWigner
  have hpre : Continuous (fun s : ℝ => (Real.exp (-(s ^ 2) / 4) : ℂ) * Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ))) := by
    fun_prop
  have hf : MemLp (fun y : ℝ => conj (u (xp.1 + y))) 2 volume := by
    have hadd := b_memLp_add_left hu xp.1
    have h2 : Integrable (fun y : ℝ => ‖conj (u (xp.1 + y))‖ ^ 2) volume := by
      simp only [Complex.norm_conj]
      exact (memLp_two_iff_integrable_sq_norm hadd.aestronglyMeasurable).1 hadd
    exact (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hadd.aestronglyMeasurable)).2 h2
  have hg : MemLp (fun y : ℝ => v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) 2 volume := by
    have hsub := b_memLp_sub_left hv xp.1
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ => v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) volume :=
      hsub.aestronglyMeasurable.mul (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).aestronglyMeasurable
    have h2 : Integrable (fun y : ℝ => ‖v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ^ 2) volume := by
      have heq : (fun y : ℝ => ‖v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))‖ ^ 2) =
          fun y : ℝ => ‖v (xp.1 - y)‖ ^ 2 := by
        ext y
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [heq]
      exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
    exact (memLp_two_iff_integrable_sq_norm hmeas).2 h2
  have hint_cont : Continuous (fun s : ℝ =>
      ∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by
    have h := b_continuous_l2_shift_integral hf hg
    have heq : (fun s : ℝ => ∫ y : ℝ, conj (u (xp.1 + (y + s))) *
        (v (xp.1 - y) * Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)))) =
        fun s : ℝ => ∫ y : ℝ, conj (u (xp.1 + y + s)) * v (xp.1 - y) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) := by
      ext s
      congr 1; ext y
      rw [add_assoc]
      ring
    rwa [heq] at h
  exact hpre.mul hint_cont

private lemma shiftCrossWigner_integrable (u v : Wavefunction)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (xp : PhaseSpace) :
    Integrable (shiftCrossWigner u v xp) volume := by
  set C : ℝ := ((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2)) / 2
  have hdom : Integrable (fun s : ℝ => C * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul C
  refine hdom.mono' (shiftCrossWigner_continuous u v hu hv xp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  have h := norm_shiftCrossWigner_le u v hu hv xp s
  have heq : -(s ^ 2) / 4 = -(1 / 4 : ℝ) * s ^ 2 := by ring
  rwa [heq] at h

private lemma integral_gauss_coherent_cross_eq (f1 f2 : Wavefunction) (hf1 : MemLp f1 2 volume) (hf2 : MemLp f2 2 volume)
    (xp : PhaseSpace) (c : ℝ) (hc : 0 < c) :
    (∫ u : ℝ, ∫ v : ℝ,
      Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
        conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
        (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)) =
    (2 * Real.pi : ℂ) *
      ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s) := by
  set ε : ℝ := 1 / (4 * Real.pi ^ 2 * c)
  have hε : 0 < ε := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf_add := b_memLp_add_left hf1 xp.1
  have hf_sub := b_memLp_sub_left hf2 xp.1
  have hf_add_sq : Integrable (fun y : ℝ => ‖f1 (xp.1 + y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf_add.aestronglyMeasurable).1 hf_add
  have hf_sub_sq : Integrable (fun y : ℝ => ‖f2 (xp.1 - y)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf_sub.aestronglyMeasurable).1 hf_sub
  have hg_y : ∀ u : ℝ, Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2) * ‖f1 (xp.1 + y)‖) volume := by
    intro u
    have hg0 : Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2))) volume := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      have h1 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) volume := by simpa using h0
      simpa [sub_eq_add_neg] using h1.comp_sub_right u
    refine ((hg0.add hf_add_sq).div_const 2).mono'
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2)).aestronglyMeasurable.mul
        hf_add.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    have hsq : (Real.exp (-((y - u) ^ 2) / 2)) ^ 2 = Real.exp (-((y - u) ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-((y - u) ^ 2) / 2) - ‖f1 (xp.1 + y)‖)]
  have hg_y2 : ∀ u : ℝ, Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2) * ‖f2 (xp.1 - y)‖) volume := by
    intro u
    have hg0 : Integrable (fun y : ℝ => Real.exp (-((y - u) ^ 2))) volume := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      have h1 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) volume := by simpa using h0
      simpa [sub_eq_add_neg] using h1.comp_sub_right u
    refine ((hg0.add hf_sub_sq).div_const 2).mono'
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-((y - u) ^ 2) / 2)).aestronglyMeasurable.mul
        hf_sub.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    have hsq : (Real.exp (-((y - u) ^ 2) / 2)) ^ 2 = Real.exp (-((y - u) ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-((y - u) ^ 2) / 2) - ‖f2 (xp.1 - y)‖)]
  -- Step A: For fixed u, evaluate the v-integral via Fubini + fourierIntegral_gaussian.
  have hinner_v : ∀ u : ℝ,
      (∫ v : ℝ,
        Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)) =
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
        ∫ y1 : ℝ, ∫ y2 : ℝ,
          ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) *
            Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ)) := by
    intro u
    have hrewrite : ∀ v : ℝ,
        Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t) =
        ∫ y : ℝ × ℝ,
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ)) := by
      intro v
      have hc1 : conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) =
          ∫ y1 : ℝ, coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (f1 (xp.1 + y1)) := by
        rw [← integral_add_left_eq_self (fun t => conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) xp.1,
          ← integral_conj]
        congr 1; ext y1
        simp [map_mul]
      have hc2 : (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t) =
          ∫ y2 : ℝ, conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * f2 (xp.1 - y2) := by
        have hsub : (fun y2 : ℝ => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * f2 (xp.1 - y2)) =
            fun y2 : ℝ => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 + -y2)) * f2 (xp.1 + -y2) := by
          ext y2
          have harg : xp.1 - y2 = xp.1 + -y2 := sub_eq_add_neg xp.1 y2
          rw [harg]
        rw [hsub, integral_neg_eq_self (fun y2 => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 + y2)) * f2 (xp.1 + y2)),
          integral_add_left_eq_self (fun t => conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t) xp.1]
      rw [hc1, hc2]
      have hmul : (∫ y1 : ℝ, coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (f1 (xp.1 + y1))) *
          (∫ y2 : ℝ, conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * f2 (xp.1 - y2)) =
          ∫ y : ℝ × ℝ,
            (coherent (xp.1 + u, xp.2 + v) (xp.1 + y.1) * conj (f1 (xp.1 + y.1))) *
            (conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y.2)) * f2 (xp.1 - y.2)) :=
        (integral_prod_mul (f := fun y1 => coherent (xp.1 + u, xp.2 + v) (xp.1 + y1) * conj (f1 (xp.1 + y1)))
          (g := fun y2 => conj (coherent (xp.1 - u, xp.2 - v) (xp.1 - y2)) * f2 (xp.1 - y2))).symm
      rw [mul_assoc, hmul, ← integral_const_mul]
      congr 1; ext ⟨y1, y2⟩
      unfold coherent
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hre1 : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, b_rpow_neg_quarter_sq]
      have hexp :
          Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          Complex.exp ((-((xp.1 + y1 - (xp.1 + u)) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((xp.2 + v) * (xp.1 + y1 - (xp.1 + u) / 2) : ℝ) : ℂ)) *
          Complex.exp ((-((xp.1 - y2 - (xp.1 - u)) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((xp.2 - v) * (xp.1 - y2 - (xp.1 - u) / 2) : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * ((y1 - y2 : ℝ) : ℂ) * (v : ℂ)) *
            Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
          ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp]
        simp only [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
            (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp ((-((xp.1 + y1 - (xp.1 + u)) ^ 2) / 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((xp.2 + v) * (xp.1 + y1 - (xp.1 + u) / 2) : ℝ) : ℂ)) *
              conj (f1 (xp.1 + y1)) *
              (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                Complex.exp ((-((xp.1 - y2 - (xp.1 - u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (((xp.2 - v) * (xp.1 - y2 - (xp.1 - u) / 2) : ℝ) : ℂ)) *
                f2 (xp.1 - y2)))
            = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
              (Complex.exp (-((ε * v ^ 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
                Complex.exp ((-((xp.1 + y1 - (xp.1 + u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((xp.2 + v) * (xp.1 + y1 - (xp.1 + u) / 2) : ℝ) : ℂ)) *
                Complex.exp ((-((xp.1 - y2 - (xp.1 - u)) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (((xp.2 - v) * (xp.1 - y2 - (xp.1 - u) / 2) : ℝ) : ℂ))) *
              conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) := by ring
        _ = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              ((Complex.exp (Complex.I * ((y1 - y2 : ℝ) : ℂ) * (v : ℂ)) *
                Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
              ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) *
              conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) := by rw [hre1, hexp]
        _ = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((y1 - y2 : ℝ) : ℂ) * (v : ℂ)) *
                Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
              ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) *
              Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ)) := by ring
    simp_rw [hrewrite]
    -- Joint integrability on ℝ × (ℝ × ℝ) for Fubini swap of v and (y1, y2)
    have hdom_vy : Integrable (fun z : ℝ × (ℝ × ℝ) =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-ε * z.1 ^ 2)) *
          ((Real.exp (-((z.2.1 - u) ^ 2) / 2) * ‖f1 (xp.1 + z.2.1)‖) *
           (Real.exp (-((z.2.2 - u) ^ 2) / 2) * ‖f2 (xp.1 - z.2.2)‖))) volume :=
      ((integrable_exp_neg_mul_sq hε).const_mul _).mul_prod ((hg_y u).mul_prod (hg_y2 u))
    have hmeas_vy : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) =>
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)) *
          ((Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          conj (f1 (xp.1 + z.2.1)) * f2 (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))) volume := by
      have m_c1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => conj (f1 (xp.1 + z.2.1))) volume :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hf_add.aestronglyMeasurable).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      have m_c2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => f2 (xp.1 - z.2.2)) volume :=
        hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      have m_cont1 : Continuous (fun z : ℝ × (ℝ × ℝ) =>
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
              Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)) *
            ((Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) : ℝ) : ℂ)) := by fun_prop
      have m_cont2 : Continuous (fun z : ℝ × (ℝ × ℝ) =>
          Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))) := by fun_prop
      exact ((m_cont1.aestronglyMeasurable.mul m_c1).mul m_c2).mul m_cont2.aestronglyMeasurable
    have hint_vy : Integrable (fun z : ℝ × (ℝ × ℝ) =>
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)) *
          ((Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          conj (f1 (xp.1 + z.2.1)) * f2 (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))) volume := by
      refine hdom_vy.mono' hmeas_vy (Filter.Eventually.of_forall fun z => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi))]
      have hp1 : ‖Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ))‖ = 1 := by
        have : Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * (z.1 : ℂ) = (((z.2.1 - z.2.2) * z.1 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hp2 : ‖Complex.exp (-(ε : ℂ) * (z.1 : ℂ) ^ 2)‖ = Real.exp (-ε * z.1 ^ 2) := by
        have : -(ε : ℂ) * (z.1 : ℂ) ^ 2 = ((-ε * z.1 ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal]
      have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (z.2.1 + z.2.2) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hp1, hp2, hp3, one_mul, mul_one]
      have hexp_split : Real.exp (-((z.2.1 - u) ^ 2) / 2 - ((z.2.2 - u) ^ 2) / 2) =
          Real.exp (-((z.2.1 - u) ^ 2) / 2) * Real.exp (-((z.2.2 - u) ^ 2) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      exact le_of_eq (by ring)
    rw [integral_integral_swap hint_vy]
    have hgauss_v : ∀ y : ℝ × ℝ,
        (∫ v : ℝ,
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
          (((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by
      intro y
      have hfactor : (fun v : ℝ =>
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) =
          fun v : ℝ =>
            ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
              ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
              conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
              Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((y.1 - y.2 : ℝ) : ℂ) * (v : ℂ)) *
              Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2)) := by
        ext v; ring
      rw [hfactor, integral_const_mul,
        fourierIntegral_gaussian (by simpa using hε : (0 : ℝ) < (ε : ℂ).re)]
      have hcexp : Complex.exp (-((y.1 - y.2 : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ))) =
          ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hcexp]
      have hexp_comb : ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
          ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ) =
          ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      calc
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ)) *
            ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ) * ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ))
            = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
              ((((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2) : ℝ) : ℂ) *
                ((Real.exp (-((y.1 - y.2) ^ 2) / (4 * ε)) : ℝ) : ℂ)) *
                conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
                Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp_comb]
    simp_rw [hgauss_v]
    rw [integral_const_mul]
    congr 1
    have hint_y : Integrable (fun y : ℝ × ℝ =>
        ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
          Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
      have hdom : Integrable (fun y : ℝ × ℝ =>
          (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖f1 (xp.1 + y.1)‖) *
          (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖f2 (xp.1 - y.2)‖)) volume :=
        (hg_y u).mul_prod (hg_y2 u)
      have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ =>
          ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
        have m1 : AEStronglyMeasurable (fun y : ℝ × ℝ => conj (f1 (xp.1 + y.1))) volume :=
          (Complex.continuous_conj.comp_aestronglyMeasurable hf_add.aestronglyMeasurable).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have m2 : AEStronglyMeasurable (fun y : ℝ × ℝ => f2 (xp.1 - y.2)) volume :=
          hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        have mc1 : Continuous (fun y : ℝ × ℝ =>
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
        have mc2 : Continuous (fun y : ℝ × ℝ =>
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by fun_prop
        exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_pos (Real.exp_pos _)]
      have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hp3, mul_one]
      have hle_exp : Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) ≤
          Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ (y.1 - y.2) ^ 2 / (4 * ε) := by positivity
        linarith
      have hprod_nn : 0 ≤ ‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖ := by positivity
      calc
        Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
            ‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖
            = Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
              (‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖) := by ring
        _ ≤ (Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2)) *
              (‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖) := mul_le_mul_of_nonneg_right hle_exp hprod_nn
        _ = (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖f1 (xp.1 + y.1)‖) *
              (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖f2 (xp.1 - y.2)‖) := by ring
    exact integral_prod _ hint_y
  simp_rw [hinner_v]
  rw [integral_const_mul]
  -- Step B: Shift y1 = s + y2, swap u inside (s, y2), and evaluate the u-Gaussian!
  have hshift_y1 : ∀ u : ℝ,
      (∫ y1 : ℝ, ∫ y2 : ℝ,
        ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) *
          Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) =
      ∫ sy : ℝ × ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ)) := by
    intro u
    -- Swap (y1, y2) -> (y2, y1), shift y1 = s + y2, then swap (y2, s) -> (s, y2)
    have hint_y12 : Integrable (fun y : ℝ × ℝ =>
        ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
          Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
      have hdom := (hg_y u).mul_prod (hg_y2 u)
      have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ =>
          ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y.1)) * f2 (xp.1 - y.2) *
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) volume := by
        have m1 : AEStronglyMeasurable (fun y : ℝ × ℝ => conj (f1 (xp.1 + y.1))) volume :=
          (Complex.continuous_conj.comp_aestronglyMeasurable hf_add.aestronglyMeasurable).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have m2 : AEStronglyMeasurable (fun y : ℝ × ℝ => f2 (xp.1 - y.2)) volume :=
          hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        have mc1 : Continuous (fun y : ℝ × ℝ =>
            ((Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
        have mc2 : Continuous (fun y : ℝ × ℝ =>
            Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))) := by fun_prop
        exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_pos (Real.exp_pos _)]
      have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (y.1 + y.2) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hp3, mul_one]
      have hle_exp : Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) ≤
          Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ (y.1 - y.2) ^ 2 / (4 * ε) := by positivity
        linarith
      calc
        Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
            ‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖
            = Real.exp (-((y.1 - u) ^ 2) / 2 - ((y.2 - u) ^ 2) / 2 - (y.1 - y.2) ^ 2 / (4 * ε)) *
              (‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖) := by ring
        _ ≤ (Real.exp (-((y.1 - u) ^ 2) / 2) * Real.exp (-((y.2 - u) ^ 2) / 2)) *
              (‖f1 (xp.1 + y.1)‖ * ‖f2 (xp.1 - y.2)‖) := mul_le_mul_of_nonneg_right hle_exp (by positivity)
        _ = (Real.exp (-((y.1 - u) ^ 2) / 2) * ‖f1 (xp.1 + y.1)‖) *
              (Real.exp (-((y.2 - u) ^ 2) / 2) * ‖f2 (xp.1 - y.2)‖) := by ring
    rw [integral_integral_swap hint_y12]
    have hshift : ∀ y2 : ℝ,
        (∫ y1 : ℝ,
          ((Real.exp (-((y1 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (y1 - y2) ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y1)) * f2 (xp.1 - y2) *
            Complex.exp (Complex.I * ((xp.2 * (y1 + y2) : ℝ) : ℂ))) =
        ∫ s : ℝ,
          ((Real.exp (-((u - (y2 + s / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y2 + s)) * f2 (xp.1 - y2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * y2 + s) : ℝ) : ℂ)) := by
      intro y2
      rw [← integral_add_right_eq_self _ y2]
      congr 1; ext s
      have hexp :
          Real.exp (-((s + y2 - u) ^ 2) / 2 - ((y2 - u) ^ 2) / 2 - (s + y2 - y2) ^ 2 / (4 * ε)) =
          Real.exp (-((u - (y2 + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) := by
        rw [← Real.exp_add]; congr 1; ring
      have harg1 : xp.1 + (s + y2) = xp.1 + y2 + s := by ring
      have harg2 : s + y2 + y2 = 2 * y2 + s := by ring
      rw [hexp, harg1, harg2, Complex.ofReal_mul]
    simp_rw [hshift]
    -- Show joint integrability on (y2, s) -> swap to (s, y2) -> pack as integral over ℝ × ℝ!
    let φ := hf1.aestronglyMeasurable.mk f1
    have hφ : StronglyMeasurable φ := hf1.aestronglyMeasurable.stronglyMeasurable_mk
    have hae : f1 =ᵐ[volume] φ := hf1.aestronglyMeasurable.ae_eq_mk
    have hmp_sy : MeasurePreserving (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2))
        (volume.prod volume) (volume.prod volume) := by
      have hf : Measurable (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) :=
        (measurable_fst.add measurable_snd).prodMk measurable_snd
      refine ⟨hf, ?_⟩
      ext s hs
      rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hs.preimage hf), Measure.prod_apply_symm hs]
      refine lintegral_congr fun y => ?_
      have hy_meas : Measurable (fun x : ℝ => (x, y)) := measurable_id.prodMk measurable_const
      have hset : (fun x : ℝ => (x, y)) ⁻¹' ((fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) ⁻¹' s) =
          (· + y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
      rw [hset]
      exact (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) y).measure_preimage
        ((hs.preimage hy_meas).nullMeasurableSet)
    have hmeas_sy : AEStronglyMeasurable (fun sy : ℝ × ℝ =>
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
      have hae_comp : (fun sy : ℝ × ℝ => f1 (xp.1 + sy.2 + sy.1)) =ᵐ[volume]
          fun sy : ℝ × ℝ => φ (xp.1 + sy.2 + sy.1) := by
        have hqmp : Measure.QuasiMeasurePreserving (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) (volume.prod volume) volume := by
          have h1 : (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) =
              (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) := by
            ext ⟨s, y⟩; simp; ring
          rw [h1]
          exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
            (Measure.quasiMeasurePreserving_fst.comp hmp_sy.quasiMeasurePreserving)
        exact hqmp.ae_eq_comp hae
      have m1 : AEStronglyMeasurable (fun sy : ℝ × ℝ => conj (f1 (xp.1 + sy.2 + sy.1))) volume :=
        (Complex.continuous_conj.comp_stronglyMeasurable
          (hφ.comp_measurable ((measurable_const.add measurable_snd).add measurable_fst))).aestronglyMeasurable.congr
          (hae_comp.symm.mono fun _ h => congrArg conj h)
      have m2 : AEStronglyMeasurable (fun sy : ℝ × ℝ => f2 (xp.1 - sy.2)) volume :=
        hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have mc1 : Continuous (fun sy : ℝ × ℝ =>
          ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
      have mc2 : Continuous (fun sy : ℝ × ℝ =>
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) := by fun_prop
      exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
    have hint_sy : Integrable (fun sy : ℝ × ℝ =>
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
      refine ⟨hmeas_sy, ?_⟩
      rw [HasFiniteIntegral]
      have hle_enorm : ∀ sy : ℝ × ℝ,
          ‖((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))‖ₑ ≤
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2) := by
        intro ⟨s, y⟩
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
          abs_of_pos (Real.exp_pos _)]
        have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [hp3, mul_one]
        have he1 : Real.exp (-((u - (y + s / 2)) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u - (y + s / 2))])
        have he2 : Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) ≤ Real.exp (-(s ^ 2) / 4) := by
          apply Real.exp_le_exp.mpr
          have hnn : 0 ≤ s ^ 2 / (4 * ε) := by positivity
          linarith
        have ham : ‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖ ≤ (‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖f1 (xp.1 + y + s)‖ - ‖f2 (xp.1 - y)‖)]
        have heprod : Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) ≤
            Real.exp (-(s ^ 2) / 4) := by
          calc
            Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε))
                ≤ 1 * Real.exp (-(s ^ 2) / 4) := mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one
            _ = Real.exp (-(s ^ 2) / 4) := one_mul _
        calc
          Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) *
              ‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖
              = (Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε))) *
                (‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖) := by ring
          _ ≤ Real.exp (-(s ^ 2) / 4) * ((‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2) :=
                mul_le_mul heprod ham (by positivity) (Real.exp_pos _).le
      refine lt_of_le_of_lt (lintegral_mono hle_enorm) ?_
      have hmeas_rhs : AEMeasurable (fun sy : ℝ × ℝ =>
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2)) (volume.prod volume) := by
        have m1 : AEMeasurable (fun sy : ℝ × ℝ => ‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2) (volume.prod volume) := by
          have hae_comp : (fun sy : ℝ × ℝ => f1 (xp.1 + sy.2 + sy.1)) =ᵐ[volume.prod volume]
              fun sy : ℝ × ℝ => φ (xp.1 + sy.2 + sy.1) := by
            have hqmp : Measure.QuasiMeasurePreserving (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) (volume.prod volume) volume := by
              have h1 : (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) =
                  (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) := by
                ext ⟨s, y⟩; simp; ring
              rw [h1]
              exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
                (Measure.quasiMeasurePreserving_fst.comp hmp_sy.quasiMeasurePreserving)
            exact hqmp.ae_eq_comp hae
          exact ((hφ.comp_measurable (by fun_prop : Measurable fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1)).norm.measurable.pow_const 2).aemeasurable.congr
            (hae_comp.symm.mono fun _ h => by dsimp only [Function.comp_apply] at h ⊢; rw [h])
        have m2 : AEMeasurable (fun sy : ℝ × ℝ => ‖f2 (xp.1 - sy.2)‖ ^ 2) (volume.prod volume) :=
          (hf_sub.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact ((by fun_prop : Continuous fun sy : ℝ × ℝ => Real.exp (-(sy.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
          (((m1.add m2).div_const 2).ennreal_ofReal)
      change (∫⁻ sy : ℝ × ℝ,
          ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2) ∂(volume.prod volume)) < ⊤
      rw [lintegral_prod _ hmeas_rhs]
      set C12 : ℝ := ((∫ t : ℝ, ‖f1 t‖ ^ 2) + (∫ t : ℝ, ‖f2 t‖ ^ 2)) / 2
      have hinner_1 : ∀ s : ℝ,
          (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2)) =
          ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) * ENNReal.ofReal C12 := by
        intro s
        have hadd_s : MemLp (fun y : ℝ => f1 (xp.1 + y + s)) 2 volume := by
          have h := b_memLp_add_left hf1 (xp.1 + s)
          have heq : (fun y : ℝ => f1 (xp.1 + s + y)) = (fun y : ℝ => f1 (xp.1 + y + s)) := by
            ext y; congr 1; ring
          rwa [heq] at h
        have h1s : Integrable (fun y : ℝ => ‖f1 (xp.1 + y + s)‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hadd_s.aestronglyMeasurable).1 hadd_s
        have hsum_int : Integrable (fun y : ℝ => (‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2) volume :=
          (h1s.add hf_sub_sq).div_const 2
        rw [lintegral_const_mul'' _ hsum_int.aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hsum_int (Filter.Eventually.of_forall fun _ => by positivity),
          integral_div, integral_add h1s hf_sub_sq]
        have heq1 : (∫ y : ℝ, ‖f1 (xp.1 + y + s)‖ ^ 2) = ∫ t : ℝ, ‖f1 t‖ ^ 2 := by
          have heq : (fun y : ℝ => ‖f1 (xp.1 + y + s)‖ ^ 2) = fun y : ℝ => ‖f1 ((xp.1 + s) + y)‖ ^ 2 := by
            ext y; rw [show xp.1 + y + s = (xp.1 + s) + y by ring]
          rw [heq, b_norm_sq_integral_add_left f1 (xp.1 + s)]
        rw [heq1, b_norm_sq_integral_sub_left f2 xp.1]
      simp_rw [hinner_1]
      rw [lintegral_mul_const _ (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 4)).measurable.ennreal_ofReal]
      have hg4 : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 4)) volume := by
        have h0 : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
          integrable_exp_neg_mul_sq (by norm_num)
        refine h0.congr (Filter.Eventually.of_forall fun s => ?_); dsimp only; congr 1; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hg4 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact (integral_prod_symm _ hint_sy).symm
  simp_rw [hshift_y1]
  -- Now swap u inside sy = (s, y2)!
  let φ := hf1.aestronglyMeasurable.mk f1
  have hφ : StronglyMeasurable φ := hf1.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f1 =ᵐ[volume] φ := hf1.aestronglyMeasurable.ae_eq_mk
  have hmp_sy : MeasurePreserving (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2))
      (volume.prod volume) (volume.prod volume) := by
    have hf : Measurable (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) :=
      (measurable_fst.add measurable_snd).prodMk measurable_snd
    refine ⟨hf, ?_⟩
    ext s hs
    rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hs.preimage hf), Measure.prod_apply_symm hs]
    refine lintegral_congr fun y => ?_
    have hy_meas : Measurable (fun x : ℝ => (x, y)) := measurable_id.prodMk measurable_const
    have hset : (fun x : ℝ => (x, y)) ⁻¹' ((fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) ⁻¹' s) =
        (· + y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s) := rfl
    rw [hset]
    exact (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) y).measure_preimage
      ((hs.preimage hy_meas).nullMeasurableSet)
  have hint_usy : Integrable (fun z : ℝ × (ℝ × ℝ) =>
      ((Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)) : ℝ) : ℂ) *
        ((Real.exp (-(z.2.1 ^ 2) / 4 - z.2.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
        conj (f1 (xp.1 + z.2.2 + z.2.1)) * f2 (xp.1 - z.2.2) *
        Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))) volume := by
    have hae_comp : (fun z : ℝ × (ℝ × ℝ) => f1 (xp.1 + z.2.2 + z.2.1)) =ᵐ[volume]
        fun z : ℝ × (ℝ × ℝ) => φ (xp.1 + z.2.2 + z.2.1) := by
      have hqmp : Measure.QuasiMeasurePreserving (fun z : ℝ × (ℝ × ℝ) => xp.1 + z.2.2 + z.2.1)
          (volume.prod (volume.prod volume)) volume := by
        have h1 : (fun z : ℝ × (ℝ × ℝ) => xp.1 + z.2.2 + z.2.1) =
            (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) ∘ Prod.snd := by
          ext ⟨u, s, y⟩; simp; ring
        rw [h1]
        exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_fst.comp (hmp_sy.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd))
      exact hqmp.ae_eq_comp hae
    have hmeas_usy : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) =>
        ((Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(z.2.1 ^ 2) / 4 - z.2.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + z.2.2 + z.2.1)) * f2 (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))) volume := by
      have m1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => conj (f1 (xp.1 + z.2.2 + z.2.1))) volume :=
        (Complex.continuous_conj.comp_stronglyMeasurable
          (hφ.comp_measurable ((measurable_const.add (measurable_snd.comp measurable_snd)).add
            (measurable_fst.comp measurable_snd)))).aestronglyMeasurable.congr
          (hae_comp.symm.mono fun _ h => congrArg conj h)
      have m2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => f2 (xp.1 - z.2.2)) volume :=
        hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      have mc1 : Continuous (fun z : ℝ × (ℝ × ℝ) =>
          ((Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)) : ℝ) : ℂ) *
            ((Real.exp (-(z.2.1 ^ 2) / 4 - z.2.1 ^ 2 / (4 * ε)) : ℝ) : ℂ)) := by fun_prop
      have mc2 : Continuous (fun z : ℝ × (ℝ × ℝ) =>
          Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))) := by fun_prop
      exact ((mc1.aestronglyMeasurable.mul m1).mul m2).mul mc2.aestronglyMeasurable
    refine ⟨hmeas_usy, ?_⟩
    rw [HasFiniteIntegral]
    have hle_enorm : ∀ z : ℝ × (ℝ × ℝ),
        ‖((Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(z.2.1 ^ 2) / 4 - z.2.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + z.2.2 + z.2.1)) * f2 (xp.1 - z.2.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * z.2.2 + z.2.1) : ℝ) : ℂ))‖ₑ ≤
        ENNReal.ofReal (Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(z.2.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + z.2.2 + z.2.1)‖ ^ 2 + ‖f2 (xp.1 - z.2.2)‖ ^ 2) / 2)) := by
      intro ⟨u, s, y⟩
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_of_pos (Real.exp_pos _)]
      have hp3 : ‖Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hp3, mul_one]
      have he2 : Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) ≤ Real.exp (-(s ^ 2) / 4) := by
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ s ^ 2 / (4 * ε) := by positivity
        linarith
      have ham : ‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖ ≤ (‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖f1 (xp.1 + y + s)‖ - ‖f2 (xp.1 - y)‖)]
      calc
        Real.exp (-((u - (y + s / 2)) ^ 2)) * Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) *
            ‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖
            = Real.exp (-((u - (y + s / 2)) ^ 2)) *
              (Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) * (‖f1 (xp.1 + y + s)‖ * ‖f2 (xp.1 - y)‖)) := by ring
        _ ≤ Real.exp (-((u - (y + s / 2)) ^ 2)) *
              (Real.exp (-(s ^ 2) / 4) * ((‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul he2 ham (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    refine lt_of_le_of_lt (lintegral_mono hle_enorm) ?_
    have hm_rhs : AEMeasurable (fun z : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(z.2.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + z.2.2 + z.2.1)‖ ^ 2 + ‖f2 (xp.1 - z.2.2)‖ ^ 2) / 2)))
        (volume.prod (volume.prod volume)) := by
      have m0 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2)))
          (volume.prod (volume.prod volume)) :=
        (by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) => Real.exp (-((z.1 - (z.2.2 + z.2.1 / 2)) ^ 2))).measurable.aemeasurable
      have m1 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => ‖f1 (xp.1 + z.2.2 + z.2.1)‖ ^ 2)
          (volume.prod (volume.prod volume)) :=
        ((hφ.comp_measurable (by fun_prop : Measurable fun z : ℝ × (ℝ × ℝ) => xp.1 + z.2.2 + z.2.1)).norm.measurable.pow_const 2).aemeasurable.congr
          (hae_comp.symm.mono fun _ h => by dsimp only [Function.comp_apply] at h ⊢; rw [h])
      have m2 : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => ‖f2 (xp.1 - z.2.2)‖ ^ 2)
          (volume.prod (volume.prod volume)) :=
        (hf_sub.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      exact m0.ennreal_ofReal.mul
        (((by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) => Real.exp (-(z.2.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
          (((m1.add m2).div_const 2).ennreal_ofReal))
    change (∫⁻ z : ℝ × (ℝ × ℝ), _ ∂(volume.prod (volume.prod volume))) < ⊤
    rw [lintegral_prod_symm _ hm_rhs]
    have hu_int : ∀ sy : ℝ × ℝ,
        (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2))) *
          (ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2))) =
        ENNReal.ofReal (Real.sqrt Real.pi) *
          (ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
            ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2)) := by
      intro ⟨s, y⟩
      rw [lintegral_mul_const _ (by fun_prop : Continuous fun u : ℝ =>
        Real.exp (-((u - (y + s / 2)) ^ 2))).measurable.ennreal_ofReal]
      congr 1
      have hg : Integrable (fun u : ℝ => Real.exp (-((u - (y + s / 2)) ^ 2))) volume := by
        have h0 : Integrable (fun u : ℝ => Real.exp (-(1 : ℝ) * u ^ 2)) volume :=
          integrable_exp_neg_mul_sq zero_lt_one
        have h1 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) volume := by simpa using h0
        simpa [sub_eq_add_neg] using h1.comp_sub_right (y + s / 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
        integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(u ^ 2))) (y + s / 2)]
      have hg1 := integral_gaussian (1 : ℝ)
      congr 1
      simpa using hg1
    simp_rw [hu_int]
    have hm_sy2 : AEMeasurable (fun sy : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (-(sy.1 ^ 2) / 4)) *
          ENNReal.ofReal ((‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2 + ‖f2 (xp.1 - sy.2)‖ ^ 2) / 2)) (volume.prod volume) := by
      have hae_sy : (fun sy : ℝ × ℝ => f1 (xp.1 + sy.2 + sy.1)) =ᵐ[volume.prod volume]
          fun sy : ℝ × ℝ => φ (xp.1 + sy.2 + sy.1) := by
        have hqmp : Measure.QuasiMeasurePreserving (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) (volume.prod volume) volume := by
          have h1 : (fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1) =
              (fun x : ℝ => xp.1 + x) ∘ Prod.fst ∘ (fun sy : ℝ × ℝ => (sy.1 + sy.2, sy.2)) := by
            ext ⟨s, y⟩; simp; ring
          rw [h1]
          exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.comp
            (Measure.quasiMeasurePreserving_fst.comp hmp_sy.quasiMeasurePreserving)
        exact hqmp.ae_eq_comp hae
      have m1 : AEMeasurable (fun sy : ℝ × ℝ => ‖f1 (xp.1 + sy.2 + sy.1)‖ ^ 2) (volume.prod volume) :=
        ((hφ.comp_measurable (by fun_prop : Measurable fun sy : ℝ × ℝ => xp.1 + sy.2 + sy.1)).norm.measurable.pow_const 2).aemeasurable.congr
          (hae_sy.symm.mono fun _ h => by dsimp only [Function.comp_apply] at h ⊢; rw [h])
      have m2 : AEMeasurable (fun sy : ℝ × ℝ => ‖f2 (xp.1 - sy.2)‖ ^ 2) (volume.prod volume) :=
        (hf_sub.aestronglyMeasurable.norm.pow 2).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact ((by fun_prop : Continuous fun sy : ℝ × ℝ => Real.exp (-(sy.1 ^ 2) / 4)).measurable.ennreal_ofReal.aemeasurable).mul
        (((m1.add m2).div_const 2).ennreal_ofReal)
    rw [lintegral_const_mul'' _ hm_sy2, lintegral_prod _ hm_sy2]
    set C12 : ℝ := ((∫ t : ℝ, ‖f1 t‖ ^ 2) + (∫ t : ℝ, ‖f2 t‖ ^ 2)) / 2
    have hinner_1 : ∀ s : ℝ,
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) *
          ENNReal.ofReal ((‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2)) =
        ENNReal.ofReal (Real.exp (-(s ^ 2) / 4)) * ENNReal.ofReal C12 := by
      intro s
      have hadd_s : MemLp (fun y : ℝ => f1 (xp.1 + y + s)) 2 volume := by
        have h := b_memLp_add_left hf1 (xp.1 + s)
        have heq : (fun y : ℝ => f1 (xp.1 + s + y)) = (fun y : ℝ => f1 (xp.1 + y + s)) := by
          ext y; congr 1; ring
        rwa [heq] at h
      have h1s : Integrable (fun y : ℝ => ‖f1 (xp.1 + y + s)‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hadd_s.aestronglyMeasurable).1 hadd_s
      have hsum_int : Integrable (fun y : ℝ => (‖f1 (xp.1 + y + s)‖ ^ 2 + ‖f2 (xp.1 - y)‖ ^ 2) / 2) volume :=
        (h1s.add hf_sub_sq).div_const 2
      rw [lintegral_const_mul'' _ hsum_int.aemeasurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hsum_int (Filter.Eventually.of_forall fun _ => by positivity),
        integral_div, integral_add h1s hf_sub_sq]
      have heq1 : (∫ y : ℝ, ‖f1 (xp.1 + y + s)‖ ^ 2) = ∫ t : ℝ, ‖f1 t‖ ^ 2 := by
        have heq : (fun y : ℝ => ‖f1 (xp.1 + y + s)‖ ^ 2) = fun y : ℝ => ‖f1 ((xp.1 + s) + y)‖ ^ 2 := by
          ext y; rw [show xp.1 + y + s = (xp.1 + s) + y by ring]
        rw [heq, b_norm_sq_integral_add_left f1 (xp.1 + s)]
      rw [heq1, b_norm_sq_integral_sub_left f2 xp.1]
    simp_rw [hinner_1]
    rw [lintegral_mul_const _ (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 4)).measurable.ennreal_ofReal]
    have hg4 : Integrable (fun s : ℝ => Real.exp (-(s ^ 2) / 4)) volume := by
      have h0 : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      refine h0.congr (Filter.Eventually.of_forall fun s => ?_); dsimp only; congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hg4 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [integral_integral_swap hint_usy]
  have hgauss_u : ∀ sy : ℝ × ℝ,
      (∫ u : ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) =
      (Real.sqrt Real.pi : ℂ) *
        (((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) := by
    intro ⟨s, y⟩
    have hfac : (fun u : ℝ =>
        ((Real.exp (-((u - (y + s / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) =
        fun u : ℝ =>
          ((Real.exp (-((u - (y + s / 2)) ^ 2)) : ℝ) : ℂ) *
          (((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) *
            Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) := by
      ext u; ring
    rw [hfac, integral_mul_const]
    congr 1
    rw [integral_complex_ofReal, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(u ^ 2))) (y + s / 2)]
    have hg1 := integral_gaussian (1 : ℝ)
    simpa using congrArg (fun r : ℝ => (r : ℂ)) hg1
  simp_rw [hgauss_u]
  rw [integral_const_mul]
  have hint_sy_final : Integrable (fun sy : ℝ × ℝ =>
      ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
        conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
        Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) volume := by
    have h1 := hint_usy.integral_prod_right
    have h2 : (fun sy : ℝ × ℝ => ∫ u : ℝ,
        ((Real.exp (-((u - (sy.2 + sy.1 / 2)) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
          Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) =
        fun sy : ℝ × ℝ => (Real.sqrt Real.pi : ℂ) *
          (((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ))) :=
      funext hgauss_u
    rw [h2] at h1
    have hne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpi)
    simpa [hne] using h1.const_mul (Real.sqrt Real.pi : ℂ)⁻¹
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at hint_sy_final
  have hprod_sy := integral_prod _ hint_sy_final
  change (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
      ((Real.sqrt Real.pi : ℂ) *
        ∫ sy : ℝ × ℝ,
          ((Real.exp (-(sy.1 ^ 2) / 4 - sy.1 ^ 2 / (4 * ε)) : ℝ) : ℂ) *
            conj (f1 (xp.1 + sy.2 + sy.1)) * f2 (xp.1 - sy.2) *
            Complex.exp (Complex.I * ((xp.2 * (2 * sy.2 + sy.1) : ℝ) : ℂ)) ∂(volume.prod volume)) = _
  rw [hprod_sy]
  have hinner_s : ∀ s : ℝ,
      (∫ y : ℝ,
        ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) =
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftCrossWigner f1 f2 xp s := by
    intro s
    unfold shiftCrossWigner
    rw [← mul_assoc, ← integral_const_mul]
    congr 1; ext y
    have hexp1 :
        ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ)) =
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) *
          (Real.exp (-(s ^ 2) / 4) : ℂ) * Complex.exp (Complex.I * ((xp.2 * s : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp only [ε]
      push_cast
      field_simp
      ring
    calc
      ((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
          conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) *
          Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))
          = (((Real.exp (-(s ^ 2) / 4 - s ^ 2 / (4 * ε)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((xp.2 * (2 * y + s) : ℝ) : ℂ))) *
            conj (f1 (xp.1 + y + s)) * f2 (xp.1 - y) := by ring
      _ = _ := by rw [hexp1]; ring
  simp_rw [hinner_s]
  -- Simplify constants: (√π)⁻¹ * (π / ε)^(1/2) * √π = 2 * π * (π * c)^(1/2)
  have hconst :
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ) =
      (2 * Real.pi : ℂ) * ((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) := by
    have hsqrt : (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpi), Complex.ofReal_one]
    have hcpow : (Real.pi / ε : ℂ) ^ (1 / 2 : ℂ) = (2 * Real.pi : ℂ) * ((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) := by
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      have hpe : (Real.pi / ε : ℂ) = ((Real.pi / ε : ℝ) : ℂ) := by push_cast; rfl
      have hpc : (Real.pi * c : ℂ) = ((Real.pi * c : ℝ) : ℂ) := by push_cast; rfl
      have h2pi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hpe, hpc, h2pi, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hval : Real.pi / ε = (2 * Real.pi) ^ 2 * (Real.pi * c) := by
        dsimp only [ε]
        field_simp
        ring
      rw [hval, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ)
          = ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) := by ring
      _ = (Real.pi / ε : ℂ) ^ (1 / 2 : ℂ) := by rw [hsqrt, one_mul]
      _ = (2 * Real.pi : ℂ) * ((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) := hcpow
  calc
    (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) *
        ((Real.sqrt Real.pi : ℂ) *
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftCrossWigner f1 f2 xp s)
        = ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * ((Real.pi / ε : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ)) *
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftCrossWigner f1 f2 xp s := by ring
    _ = (2 * Real.pi : ℂ) * (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ)) *
          ∫ s : ℝ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2) * shiftCrossWigner f1 f2 xp s) := by
          rw [hconst]; ring
    _ = (2 * Real.pi : ℂ) *
          ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s) := by
          congr 1
          rw [← integral_const_mul]
          congr 1; ext s
          simp [smul_eq_mul, mul_assoc]


private lemma b_inner_coherent_continuous (f : Wavefunction) (hf : MemLp f 2 volume) :
    Continuous (fun z : PhaseSpace => ∫ t : ℝ, conj (coherent z t) * f t) := by
  rw [continuous_iff_continuousAt]
  intro z0
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2)) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    simpa [sub_eq_add_neg] using h0.comp_sub_right z0.1
  have hbound_int : Integrable
      (fun t : ℝ =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) +
          ‖f t‖ ^ 2) / 2) volume :=
    ((hg.const_mul _).add hf2).div_const 2
  have hnhds : ∀ᶠ z : PhaseSpace in nhds z0, |z.1 - z0.1| < 1 := by
    have hopen : IsOpen {z : PhaseSpace | |z.1 - z0.1| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
    exact hopen.mem_nhds (by simp)
  refine continuousAt_of_dominated
    (bound := fun t : ℝ =>
      ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) +
        ‖f t‖ ^ 2) / 2)
    ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun z =>
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (b_coherent_continuous z).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · refine hnhds.mono fun z hz => Filter.Eventually.of_forall fun t => ?_
    simp only [norm_mul, Complex.norm_conj]
    have hsq : ‖coherent z t‖ ^ 2 ≤
        (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - z0.1) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, b_coherent_normSq, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hdx : (z.1 - z0.1) ^ 2 ≤ 1 := by
        have h1 : |z.1 - z0.1| ≤ 1 := le_of_lt hz
        rw [← sq_abs]
        nlinarith [abs_nonneg (z.1 - z0.1)]
      have hsplit : (t - z0.1) ^ 2 ≤ 2 * (t - z.1) ^ 2 + 2 * (z.1 - z0.1) ^ 2 := by
        nlinarith [sq_nonneg ((t - z.1) - (z.1 - z0.1))]
      nlinarith
    nlinarith [sq_nonneg (‖coherent z t‖ - ‖f t‖)]
  · refine Filter.Eventually.of_forall fun t => ?_
    have hc : Continuous (fun z : PhaseSpace => conj (coherent z t) * f t) := by
      unfold coherent; fun_prop
    exact hc.continuousAt

private lemma crossWigner_pointwise_bound_of_integrable (f1 f2 : Wavefunction)
    (hf1 : MemLp f1 2 volume) (hf2 : MemLp f2 2 volume) (xp : PhaseSpace)
    (huv_int : Integrable (fun uv : PhaseSpace =>
      Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) volume) :
    ‖shiftCrossWigner f1 f2 xp 0‖ / Real.pi ≤
      (1 / Real.pi) *
        ∫ uv : PhaseSpace,
          Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlim : Filter.Tendsto
      (fun c : ℝ =>
        ∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s))
      Filter.atTop (nhds (shiftCrossWigner f1 f2 xp 0)) := by
    have h0 := Real.tendsto_integral_gaussian_smul'
      (shiftCrossWigner_integrable f1 f2 hf1 hf2 xp)
      (shiftCrossWigner_continuous f1 f2 hf1 hf2 xp).continuousAt (v := (0 : ℝ))
    refine h0.congr fun c => ?_
    congr 1; ext s
    simp only [Module.finrank_self, Nat.cast_one, zero_sub, norm_neg, Real.norm_eq_abs]
    congr 2
    rw [show ((|s| : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 by rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]]
  have hlim_norm : Filter.Tendsto
      (fun c : ℝ =>
        ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s)‖ / Real.pi)
      Filter.atTop (nhds (‖shiftCrossWigner f1 f2 xp 0‖ / Real.pi)) :=
    (hlim.norm).div_const Real.pi
  have hle_eventually : ∀ᶠ c : ℝ in Filter.atTop,
      ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s)‖ / Real.pi ≤
      (1 / Real.pi) *
        ∫ uv : PhaseSpace,
          Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) := by
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with c hc
    have hc' : 0 < c := hc
    have hEq := integral_gauss_coherent_cross_eq f1 f2 hf1 hf2 xp c hc'
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hnorm_eq :
        ‖∫ s : ℝ, (((Real.pi * c : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (s : ℂ) ^ 2)) • shiftCrossWigner f1 f2 xp s)‖ =
        ‖∫ u : ℝ, ∫ v : ℝ,
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)‖ / (2 * Real.pi) := by
      have h2pi_c : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi_c] at hEq
      have hn := congrArg norm hEq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos] at hn
      rw [hn, mul_div_cancel_left₀ _ h2pi_pos.ne']
    rw [hnorm_eq]
    have huv_bound :
        ‖∫ u : ℝ, ∫ v : ℝ,
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)‖ ≤
        (2 * Real.pi) *
          ∫ uv : PhaseSpace,
            Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) := by
      have hc1_cont := b_inner_coherent_continuous f1 hf1
      have hc2_cont := b_inner_coherent_continuous f2 hf2
      have hbd_uv : ∀ uv : PhaseSpace,
          ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)‖ ≤
          (2 * Real.pi) *
            (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) := by
        intro uv
        simp only [norm_mul, Complex.norm_conj]
        have he1 : ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
          rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
          have : 0 ≤ 1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 := by positivity
          linarith
        have he2 : ‖Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [he2, mul_one]
        have hq_norm : ∀ (f : Wavefunction) (z : PhaseSpace),
            ‖∫ t : ℝ, conj (coherent z t) * f t‖ = Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f z) := by
          intro f z
          unfold pureHusimi
          rw [Real.sqrt_div (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
            Real.sqrt_sq (norm_nonneg _), mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr h2pi_pos)]
        rw [hq_norm f1, hq_norm f2]
        have h2pi_eq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt h2pi_pos.le
        have hprod_eq :
            Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) =
            (2 * Real.pi) *
              (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) := by
          calc
            Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)))
                = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                  (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                    Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) := by ring
            _ = _ := by rw [h2pi_eq]
        calc
          ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2))) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)))
              = ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ))‖ *
                ((2 * Real.pi) *
                  (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                    Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)))) := by
                    rw [mul_assoc, hprod_eq]
          _ ≤ 1 * ((2 * Real.pi) *
                (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)))) :=
                mul_le_mul_of_nonneg_right he1 (by positivity)
          _ = _ := one_mul _
      have hint_2d : Integrable (fun uv : PhaseSpace =>
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)) volume := by
        have hcont : Continuous (fun uv : PhaseSpace =>
            Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
              conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
              (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)) := by
          have hc1 : Continuous (fun uv : PhaseSpace =>
              conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t)) :=
            Complex.continuous_conj.comp (hc1_cont.comp ((continuous_const.add continuous_fst).prodMk
              (continuous_const.add continuous_snd)))
          have hc2 : Continuous (fun uv : PhaseSpace =>
              ∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t) :=
            hc2_cont.comp ((continuous_const.sub continuous_fst).prodMk
              (continuous_const.sub continuous_snd))
          exact (((by fun_prop : Continuous fun uv : PhaseSpace =>
            Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ))).mul hc1).mul hc2)
        exact (huv_int.const_mul (2 * Real.pi)).mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall hbd_uv)
      rw [← integral_prod _ hint_2d]
      calc
        ‖∫ uv : PhaseSpace,
          Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
            conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
            (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)‖
            ≤ ∫ uv : PhaseSpace,
                ‖Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * uv.2 ^ 2 : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((uv.1 * xp.2 - xp.1 * uv.2 : ℝ) : ℂ)) *
                  conj (∫ t : ℝ, conj (coherent (xp.1 + uv.1, xp.2 + uv.2) t) * f1 t) *
                  (∫ t : ℝ, conj (coherent (xp.1 - uv.1, xp.2 - uv.2) t) * f2 t)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ uv : PhaseSpace, (2 * Real.pi) *
              (Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) :=
              integral_mono hint_2d.norm (huv_int.const_mul _) hbd_uv
        _ = (2 * Real.pi) *
              ∫ uv : PhaseSpace,
                Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) :=
              integral_const_mul _ _
    calc
      ‖∫ u : ℝ, ∫ v : ℝ,
        Complex.exp (-((1 / (4 * Real.pi ^ 2 * c) * v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((u * xp.2 - xp.1 * v : ℝ) : ℂ)) *
          conj (∫ t : ℝ, conj (coherent (xp.1 + u, xp.2 + v) t) * f1 t) *
          (∫ t : ℝ, conj (coherent (xp.1 - u, xp.2 - v) t) * f2 t)‖ / (2 * Real.pi) / Real.pi
          ≤ ((2 * Real.pi) *
              ∫ uv : PhaseSpace,
                Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                  Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2))) / (2 * Real.pi) / Real.pi := by
            gcongr
      _ = (1 / Real.pi) *
            ∫ uv : PhaseSpace,
              Real.sqrt (pureHusimi f1 (xp.1 + uv.1, xp.2 + uv.2)) *
                Real.sqrt (pureHusimi f2 (xp.1 - uv.1, xp.2 - uv.2)) := by
            field_simp
  exact le_of_tendsto hlim_norm hle_eventually

private lemma b_sqrt_pureHusimi_eq (f : Wavefunction) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi f xp) =
      ‖∫ t : ℝ, conj (coherent xp t) * f t‖ / Real.sqrt (2 * Real.pi) := by
  unfold pureHusimi
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma b_sqrt_pureHusimi_sub_le {f g : Wavefunction}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi (fun t => f t - g t) xp) ≤
      Real.sqrt (pureHusimi f xp) + Real.sqrt (pureHusimi g xp) := by
  rw [b_sqrt_pureHusimi_eq, b_sqrt_pureHusimi_eq, b_sqrt_pureHusimi_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have heq : (∫ t : ℝ, conj (coherent xp t) * (f t - g t)) =
      (∫ t : ℝ, conj (coherent xp t) * f t) - (∫ t : ℝ, conj (coherent xp t) * g t) := by
    have hmul : (fun t : ℝ => conj (coherent xp t) * (f t - g t)) =
        (fun t : ℝ => conj (coherent xp t) * f t - conj (coherent xp t) * g t) := by
      ext t; ring
    rw [hmul, integral_sub (b_integrable_conj_coherent_mul hf xp) (b_integrable_conj_coherent_mul hg xp)]
  rw [heq]
  exact norm_sub_le _ _

private lemma b_sqrt_pureHusimi_add_le {f g : Wavefunction}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi (fun t => f t + g t) xp) ≤
      Real.sqrt (pureHusimi f xp) + Real.sqrt (pureHusimi g xp) := by
  rw [b_sqrt_pureHusimi_eq, b_sqrt_pureHusimi_eq, b_sqrt_pureHusimi_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have heq : (∫ t : ℝ, conj (coherent xp t) * (f t + g t)) =
      (∫ t : ℝ, conj (coherent xp t) * f t) + (∫ t : ℝ, conj (coherent xp t) * g t) := by
    have hmul : (fun t : ℝ => conj (coherent xp t) * (f t + g t)) =
        (fun t : ℝ => conj (coherent xp t) * f t + conj (coherent xp t) * g t) := by
      ext t; ring
    rw [hmul, integral_add (b_integrable_conj_coherent_mul hf xp) (b_integrable_conj_coherent_mul hg xp)]
  rw [heq]
  exact norm_add_le _ _

private lemma wh_H1_lipschitz :
    OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1.H1 := by
  intro ψ φ hψ hφ hQψ hQφ
  let u : Wavefunction := fun t => ψ t - φ t
  let v : Wavefunction := fun t => ψ t + φ t
  have hu : MemLp u 2 volume := hψ.sub hφ
  have hv : MemLp v 2 volume := hψ.add hφ
  have hQu : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi u xp)) volume := by
    have hcont : Continuous (fun xp : PhaseSpace => Real.sqrt (pureHusimi u xp)) :=
      Real.continuous_sqrt.comp (b_pureHusimi_continuous u hu)
    refine (hQψ.add hQφ).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun xp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact b_sqrt_pureHusimi_sub_le hψ hφ xp
  have hQv : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi v xp)) volume := by
    have hcont : Continuous (fun xp : PhaseSpace => Real.sqrt (pureHusimi v xp)) :=
      Real.continuous_sqrt.comp (b_pureHusimi_continuous v hv)
    refine (hQψ.add hQφ).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun xp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact b_sqrt_pureHusimi_add_le hψ hφ xp
  have hQu_fin : (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi u xp))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQu (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hQv_fin : (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi v xp))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQv (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hdouble_eq := b_lintegral_husimi_double_pair u v hu hv
  have hdouble_fin :
      (∫⁻ xp : PhaseSpace, ∫⁻ uv : PhaseSpace,
        ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2)))) < ⊤ := by
    rw [hdouble_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hQu_fin hQv_fin)
  have houter_meas : Measurable (fun xp : PhaseSpace => ∫⁻ uv : PhaseSpace,
      ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
        Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2)))) := by
    have hqu_cont := Real.continuous_sqrt.comp (b_pureHusimi_continuous u hu)
    have hqv_cont := Real.continuous_sqrt.comp (b_pureHusimi_continuous v hv)
    have h4 : Continuous (fun z : PhaseSpace × PhaseSpace =>
        Real.sqrt (pureHusimi u (z.1.1 + z.2.1, z.1.2 + z.2.2)) *
          Real.sqrt (pureHusimi v (z.1.1 - z.2.1, z.1.2 - z.2.2))) :=
      (hqu_cont.comp (((continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)))).mul
      (hqv_cont.comp (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))))
    exact h4.measurable.ennreal_ofReal.lintegral_prod_right'
  have hae_fin : ∀ᵐ xp : PhaseSpace ∂volume,
      (∫⁻ uv : PhaseSpace,
        ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2)))) < ⊤ :=
    ae_lt_top houter_meas hdouble_fin.ne
  have hpi : 0 < Real.pi := Real.pi_pos
  have hae_le : ∀ᵐ xp : PhaseSpace ∂volume,
      ENNReal.ofReal |pureWigner ψ xp - pureWigner φ xp| ≤
        ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ uv : PhaseSpace,
            ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) := by
    filter_upwards [hae_fin] with xp hxp_fin
    have huv_cont : Continuous (fun uv : PhaseSpace =>
        Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) := by
      have hqu_cont := Real.continuous_sqrt.comp (b_pureHusimi_continuous u hu)
      have hqv_cont := Real.continuous_sqrt.comp (b_pureHusimi_continuous v hv)
      exact (hqu_cont.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))).mul
        (hqv_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
    have huv_int : Integrable (fun uv : PhaseSpace =>
        Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
          Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) volume := by
      refine ⟨huv_cont.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ uv : PhaseSpace,
          ‖Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
            Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))‖ₑ) =
          ∫⁻ uv : PhaseSpace,
            ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
              Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) := by
        refine lintegral_congr fun uv => ?_
        rw [Real.enorm_eq_ofReal (by positivity)]
      rwa [heq]
    have hpt1 : |pureWigner ψ xp - pureWigner φ xp| ≤ ‖shiftCrossWigner u v xp 0‖ / Real.pi := by
      rw [pureWigner_sub_eq_cross ψ φ hψ hφ xp, abs_div, abs_of_pos hpi]
      exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpi.le
    have hpt := hpt1.trans (crossWigner_pointwise_bound_of_integrable u v hu hv xp huv_int)
    rw [← ofReal_integral_eq_lintegral_ofReal huv_int (Filter.Eventually.of_forall fun _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpt
  have hlint_le :
      (∫⁻ xp : PhaseSpace, ENNReal.ofReal |pureWigner ψ xp - pureWigner φ xp|) ≤
        ENNReal.ofReal ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
          (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) / (4 * Real.pi)) := by
    calc
      (∫⁻ xp : PhaseSpace, ENNReal.ofReal |pureWigner ψ xp - pureWigner φ xp|)
          ≤ ∫⁻ xp : PhaseSpace,
              ENNReal.ofReal (1 / Real.pi) *
                ∫⁻ uv : PhaseSpace,
                  ENNReal.ofReal (Real.sqrt (pureHusimi u (xp.1 + uv.1, xp.2 + uv.2)) *
                    Real.sqrt (pureHusimi v (xp.1 - uv.1, xp.2 - uv.2))) :=
            lintegral_mono_ae hae_le
      _ = ENNReal.ofReal (1 / Real.pi) *
            (ENNReal.ofReal (1 / 4 : ℝ) *
              ((∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi u xp))) *
               (∫⁻ xp : PhaseSpace, ENNReal.ofReal (Real.sqrt (pureHusimi v xp))))) := by
            rw [lintegral_const_mul _ houter_meas, hdouble_eq]
      _ = ENNReal.ofReal (1 / Real.pi) *
            (ENNReal.ofReal (1 / 4 : ℝ) *
              (ENNReal.ofReal (∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
               ENNReal.ofReal (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hQu (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _),
              ← ofReal_integral_eq_lintegral_ofReal hQv (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
      _ = ENNReal.ofReal ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
            (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) / (4 * Real.pi)) := by
            have hMu_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp) :=
              integral_nonneg fun _ => Real.sqrt_nonneg _
            have hMv_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp) :=
              integral_nonneg fun _ => Real.sqrt_nonneg _
            rw [← ENNReal.ofReal_mul hMu_nn, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 4),
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
            congr 1
            ring
  have hdiff_meas : AEStronglyMeasurable (fun xp : PhaseSpace => |pureWigner ψ xp - pureWigner φ xp|) volume :=
    (continuous_abs.comp_stronglyMeasurable
      ((b_pureWigner_stronglyMeasurable ψ hψ).sub (b_pureWigner_stronglyMeasurable φ hφ))).aestronglyMeasurable
  have hdiff_int : Integrable (fun xp : PhaseSpace => |pureWigner ψ xp - pureWigner φ xp|) volume := by
    refine ⟨hdiff_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hfin : (∫⁻ xp : PhaseSpace, ‖|pureWigner ψ xp - pureWigner φ xp|‖ₑ) =
        ∫⁻ xp : PhaseSpace, ENNReal.ofReal |pureWigner ψ xp - pureWigner φ xp| := by
      refine lintegral_congr fun xp => ?_
      rw [Real.enorm_eq_ofReal (abs_nonneg _)]
    rw [hfin]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hdiff_int, ?_⟩
  have hMu_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp) :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  have hMv_nn : 0 ≤ ∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp) :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  have h1 : (∫ xp : PhaseSpace, |pureWigner ψ xp - pureWigner φ xp|) ≤
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
        (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) / (4 * Real.pi) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  have hMv_le : (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) ≤
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) + (∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp)) := by
    calc
      (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp))
          ≤ ∫ xp : PhaseSpace, (Real.sqrt (pureHusimi ψ xp) + Real.sqrt (pureHusimi φ xp)) :=
            integral_mono hQv (hQψ.add hQφ) (fun xp => b_sqrt_pureHusimi_add_le hψ hφ xp)
      _ = (∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) + (∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp)) :=
            integral_add hQψ hQφ
  calc
    (∫ xp : PhaseSpace, |pureWigner ψ xp - pureWigner φ xp|)
        ≤ (∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
            (∫ xp : PhaseSpace, Real.sqrt (pureHusimi v xp)) / (4 * Real.pi) := h1
    _ ≤ (∫ xp : PhaseSpace, Real.sqrt (pureHusimi u xp)) *
          ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) +
           (∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp))) / (4 * Real.pi) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hMv_le hMu_nn
end WH_H1_Lipschitz

section WH_H2_Hermite
/-! ### Section 1: Coherent states, Bargmann overlap `d_B`, and reproducing kernel -/

private noncomputable def d_B (f : Wavefunction) (xp : PhaseSpace) : ℂ :=
  ∫ t : ℝ, conj (coherent xp t) * f t

private lemma d_rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma d_rpow_neg_quarter_mul_sqrt :
    Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.sqrt Real.pi = Real.rpow Real.pi ((1 : ℝ) / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change Real.pi ^ (-(1 : ℝ) / 4) * Real.sqrt Real.pi = Real.pi ^ ((1 : ℝ) / 4)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi]
  norm_num

private lemma d_rpow_neg_quarter_mul_quarter :
    Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.rpow Real.pi ((1 : ℝ) / 4) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change Real.pi ^ (-(1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) = 1
  rw [← Real.rpow_add hpi]
  norm_num

private lemma d_coherent_norm (xp : PhaseSpace) (t : ℝ) :
    ‖coherent xp t‖ = Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((t - xp.1) ^ 2) / 2) := by
  unfold coherent
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrp : 0 < Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hpi (-(1 : ℝ) / 4)
  have h1 : ‖Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ)‖ = Real.exp (-((t - xp.1) ^ 2) / 2) := by
    rw [Complex.norm_exp, Complex.ofReal_re]
  have h2 : ‖Complex.exp (Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [abs_of_pos hrp, h1, h2, mul_one]

private lemma d_coherent_normSq (xp : PhaseSpace) (t : ℝ) :
    Complex.normSq (coherent xp t) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
  rw [Complex.normSq_eq_norm_sq, d_coherent_norm, mul_pow, d_rpow_neg_quarter_sq, sq, ← Real.exp_add]
  congr 2; ring

private lemma d_coherent_norm_le (xp : PhaseSpace) (t : ℝ) :
    ‖coherent xp t‖ ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := by
  rw [d_coherent_norm]
  have hrp : 0 ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_nonneg Real.pi_pos.le _
  have hexp : Real.exp (-((t - xp.1) ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (t - xp.1)]
  nlinarith

private lemma d_coherent_continuous (xp : PhaseSpace) : Continuous (coherent xp) := by
  unfold coherent
  fun_prop

private lemma d_coherent_memLp (xp : PhaseSpace) : MemLp (coherent xp) 2 volume := by
  have hnorm : ∀ t : ℝ, ‖coherent xp t‖ ^ 2 =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, d_coherent_normSq]
  have hint_g : Integrable (fun t : ℝ => Real.exp (-((t - xp.1) ^ 2))) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq zero_lt_one
    have h1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by simpa using h0
    simpa [sub_eq_add_neg] using h1.comp_sub_right xp.1
  have hint_sq : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume := by
    simp_rw [hnorm]
    exact hint_g.const_mul _
  exact (memLp_two_iff_integrable_sq_norm (d_coherent_continuous xp).aestronglyMeasurable).2 hint_sq

private lemma d_integrable_conj_coherent_mul {f : Wavefunction} (hf : MemLp f 2 volume)
    (xp : PhaseSpace) :
    Integrable (fun t : ℝ => conj (coherent xp t) * f t) volume := by
  have hc2 : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (d_coherent_continuous xp).aestronglyMeasurable).1 (d_coherent_memLp xp)
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hdom : Integrable (fun t : ℝ => (‖coherent xp t‖ ^ 2 + ‖f t‖ ^ 2) / 2) volume :=
    (hc2.add hf2).div_const 2
  have hmeas : AEStronglyMeasurable (fun t : ℝ => conj (coherent xp t) * f t) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (d_coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun t => ?_)
  simp only [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]

private lemma d_sqrt_pureHusimi_eq (f : Wavefunction) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi f xp) = ‖d_B f xp‖ / Real.sqrt (2 * Real.pi) := by
  unfold pureHusimi d_B
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma d_B_continuous {f : Wavefunction} (hf : MemLp f 2 volume) :
    Continuous (d_B f) := by
  unfold d_B
  rw [continuous_iff_continuousAt]
  intro xp0
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2)) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    simpa [sub_eq_add_neg] using h0.comp_sub_right xp0.1
  have hbound_int : Integrable
      (fun t : ℝ =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
          ‖f t‖ ^ 2) / 2) volume :=
    ((hg.const_mul _).add hf2).div_const 2
  have hnhds : ∀ᶠ xp : PhaseSpace in 𝓝 xp0, |xp.1 - xp0.1| < 1 := by
    have hopen : IsOpen {xp : PhaseSpace | |xp.1 - xp0.1| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
    exact hopen.mem_nhds (by simp)
  refine continuousAt_of_dominated
    (bound := fun t : ℝ =>
      ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
        ‖f t‖ ^ 2) / 2)
    ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun xp =>
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (d_coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · refine hnhds.mono fun xp hxp => Eventually.of_forall fun t => ?_
    simp only [norm_mul, Complex.norm_conj]
    have hsq : ‖coherent xp t‖ ^ 2 ≤
        (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, d_coherent_normSq, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hdx : (xp.1 - xp0.1) ^ 2 ≤ 1 := by
        have h1 : |xp.1 - xp0.1| ≤ 1 := le_of_lt hxp
        rw [← sq_abs]
        nlinarith [abs_nonneg (xp.1 - xp0.1)]
      have hsplit : (t - xp0.1) ^ 2 ≤ 2 * (t - xp.1) ^ 2 + 2 * (xp.1 - xp0.1) ^ 2 := by
        nlinarith [sq_nonneg ((t - xp.1) - (xp.1 - xp0.1))]
      nlinarith
    nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]
  · refine Eventually.of_forall fun t => ?_
    have hc : Continuous (fun xp : PhaseSpace => conj (coherent xp t) * f t) := by
      unfold coherent
      fun_prop
    exact hc.continuousAt

private lemma d_integrable_B_of_sqrt_pureHusimi {f : Wavefunction} (hf : MemLp f 2 volume)
    (hQ : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi f xp)) volume) :
    Integrable (d_B f) volume := by
  have hnorm : Integrable (fun xp : PhaseSpace => ‖d_B f xp‖) volume := by
    have hmul := hQ.const_mul (Real.sqrt (2 * Real.pi))
    have heq : (fun xp : PhaseSpace => Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f xp)) =
        fun xp : PhaseSpace => ‖d_B f xp‖ := by
      ext xp
      rw [d_sqrt_pureHusimi_eq, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
    rwa [heq] at hmul
  exact (integrable_norm_iff (d_B_continuous hf).aestronglyMeasurable).mp hnorm

private lemma d_integrable_sqrt_pureHusimi_of_B {f : Wavefunction}
    (hBf : Integrable (d_B f) volume) :
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi f xp)) volume := by
  simp_rw [d_sqrt_pureHusimi_eq]
  exact hBf.norm.div_const _

private lemma d_B_add {f g : Wavefunction} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (xp : PhaseSpace) :
    d_B (fun t => f t + g t) xp = d_B f xp + d_B g xp := by
  unfold d_B
  have hmul : (fun t : ℝ => conj (coherent xp t) * (f t + g t)) =
      fun t : ℝ => conj (coherent xp t) * f t + conj (coherent xp t) * g t := by
    ext t; ring
  rw [hmul, integral_add (d_integrable_conj_coherent_mul hf xp) (d_integrable_conj_coherent_mul hg xp)]

private lemma d_B_sub {f g : Wavefunction} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (xp : PhaseSpace) :
    d_B (fun t => f t - g t) xp = d_B f xp - d_B g xp := by
  unfold d_B
  have hmul : (fun t : ℝ => conj (coherent xp t) * (f t - g t)) =
      fun t : ℝ => conj (coherent xp t) * f t - conj (coherent xp t) * g t := by
    ext t; ring
  rw [hmul, integral_sub (d_integrable_conj_coherent_mul hf xp) (d_integrable_conj_coherent_mul hg xp)]

private lemma d_B_const_mul (c : ℂ) (f : Wavefunction) (xp : PhaseSpace) :
    d_B (fun t => c * f t) xp = c * d_B f xp := by
  unfold d_B
  have hmul : (fun t : ℝ => conj (coherent xp t) * (c * f t)) =
      fun t : ℝ => c * (conj (coherent xp t) * f t) := by
    ext t; ring
  rw [hmul, integral_const_mul]

private lemma d_B_sum {ι : Type*} (s : Finset ι) (g : ι → Wavefunction)
    (hg : ∀ i ∈ s, MemLp (g i) 2 volume) (xp : PhaseSpace) :
    d_B (fun t => ∑ i ∈ s, g i t) xp = ∑ i ∈ s, d_B (g i) xp := by
  unfold d_B
  have hmul : (fun t : ℝ => conj (coherent xp t) * ∑ i ∈ s, g i t) =
      fun t : ℝ => ∑ i ∈ s, conj (coherent xp t) * g i t := by
    ext t; rw [Finset.mul_sum]
  rw [hmul, integral_finsetSum s fun i hi => d_integrable_conj_coherent_mul (hg i hi) xp]

private lemma d_coherent_inner (xp yq : PhaseSpace) :
    d_B (coherent yq) xp =
      Complex.exp ((-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4 : ℝ) : ℂ) +
        Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) := by
  unfold d_B
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpt : ∀ t : ℝ,
      conj (coherent xp t) * coherent yq t =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
          Complex.exp ((-((xp.1 - yq.1) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((yq.2 - xp.2 : ℝ) : ℂ) * ((t - (xp.1 + yq.1) / 2 : ℝ) : ℂ)) *
            Complex.exp (-((1 : ℝ) : ℂ) * ((t - (xp.1 + yq.1) / 2 : ℝ) : ℂ) ^ 2)) := by
    intro t
    unfold coherent
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hpi_sq :
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, d_rpow_neg_quarter_sq]
    have hexp :
        Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          (Complex.exp ((-((t - yq.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((yq.2 * (t - yq.1 / 2) : ℝ) : ℂ))) =
        Complex.exp ((-((xp.1 - yq.1) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((yq.2 - xp.2 : ℝ) : ℂ) * ((t - (xp.1 + yq.1) / 2 : ℝ) : ℂ)) *
            Complex.exp (-((1 : ℝ) : ℂ) * ((t - (xp.1 + yq.1) / 2 : ℝ) : ℂ) ^ 2)) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-((t - yq.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((yq.2 * (t - yq.1 / 2) : ℝ) : ℂ)))
          = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
            (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
              (Complex.exp ((-((t - yq.1) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((yq.2 * (t - yq.1 / 2) : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hpi_sq, hexp]; ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub_right_eq_self
      (fun s : ℝ => Complex.exp (Complex.I * ((yq.2 - xp.2 : ℝ) : ℂ) * (s : ℂ)) *
        Complex.exp (-((1 : ℝ) : ℂ) * (s : ℂ) ^ 2)) ((xp.1 + yq.1) / 2),
    fourierIntegral_gaussian (by norm_num : (0 : ℝ) < ((1 : ℝ) : ℂ).re)]
  have hsqrt_pi : ((Real.pi : ℂ) / ((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.ofReal_one, div_one, ← Complex.ofReal_cpow hpi.le, Real.sqrt_eq_rpow]
  rw [hsqrt_pi]
  have hcancel : (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpi), Complex.ofReal_one]
  calc
    (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
        Complex.exp ((-((xp.1 - yq.1) ^ 2 / 4 : ℝ) : ℂ) +
          Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) *
        ((Real.sqrt Real.pi : ℂ) *
          Complex.exp (-((yq.2 - xp.2 : ℝ) : ℂ) ^ 2 / (4 * ((1 : ℝ) : ℂ))))
        = ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          (Complex.exp ((-((xp.1 - yq.1) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) *
            Complex.exp (-((yq.2 - xp.2 : ℝ) : ℂ) ^ 2 / (4 * ((1 : ℝ) : ℂ)))) := by ring
    _ = Complex.exp ((-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4 : ℝ) : ℂ) +
          Complex.I * (((yq.2 * xp.1 - xp.2 * yq.1) / 2 : ℝ) : ℂ)) := by
          rw [hcancel, one_mul, ← Complex.exp_add]
          congr 1
          push_cast
          ring

private lemma d_coherent_inner_norm (xp yq : PhaseSpace) :
    ‖d_B (coherent yq) xp‖ = Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) := by
  rw [d_coherent_inner, Complex.norm_exp]
  congr 1
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re]
  simp

private lemma d_integrable_exp_2d (a x0 p0 : ℝ) (ha : 0 < a) :
    Integrable (fun xp : PhaseSpace => Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2))) volume := by
  have hx : Integrable (fun x : ℝ => Real.exp (-a * (x - x0) ^ 2)) volume := by
    simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq ha).comp_sub_right x0
  have hp : Integrable (fun p : ℝ => Real.exp (-a * (p - p0) ^ 2)) volume := by
    simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq ha).comp_sub_right p0
  have heq : (fun xp : PhaseSpace => Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2))) =
      fun xp : ℝ × ℝ => Real.exp (-a * (xp.1 - x0) ^ 2) * Real.exp (-a * (xp.2 - p0) ^ 2) := by
    ext xp; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact hx.mul_prod hp

private lemma d_integral_exp_2d (a x0 p0 : ℝ) (ha : 0 < a) :
    (∫ xp : PhaseSpace, Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2))) = Real.pi / a := by
  have heq : (fun xp : PhaseSpace => Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2))) =
      fun xp : ℝ × ℝ => Real.exp (-a * (xp.1 - x0) ^ 2) * Real.exp (-a * (xp.2 - p0) ^ 2) := by
    ext xp; rw [← Real.exp_add]; congr 1; ring
  change (∫ xp : ℝ × ℝ, Real.exp (-a * ((xp.1 - x0) ^ 2 + (xp.2 - p0) ^ 2)) ∂(volume.prod volume)) = _
  rw [heq,
    integral_prod_mul (f := fun x : ℝ => Real.exp (-a * (x - x0) ^ 2))
      (g := fun p : ℝ => Real.exp (-a * (p - p0) ^ 2)),
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-a * x ^ 2)) x0,
    integral_sub_right_eq_self (fun p : ℝ => Real.exp (-a * p ^ 2)) p0,
    integral_gaussian a, Real.mul_self_sqrt (by positivity)]

private lemma d_coherent_inner_integrable (yq : PhaseSpace) :
    Integrable (d_B (coherent yq)) volume := by
  have hcont : Continuous (d_B (coherent yq)) := d_B_continuous (d_coherent_memLp yq)
  refine (integrable_norm_iff hcont.aestronglyMeasurable).mp ?_
  have heq : (fun xp : PhaseSpace => ‖d_B (coherent yq) xp‖) =
      fun xp : PhaseSpace => Real.exp (-(1 / 4 : ℝ) * ((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2)) := by
    ext xp; rw [d_coherent_inner_norm]; congr 1; ring
  rw [heq]
  exact d_integrable_exp_2d (1 / 4) yq.1 yq.2 (by norm_num)

private lemma d_coherent_inner_integral_norm (yq : PhaseSpace) :
    (∫ xp : PhaseSpace, ‖d_B (coherent yq) xp‖) = 4 * Real.pi := by
  have heq : (fun xp : PhaseSpace => ‖d_B (coherent yq) xp‖) =
      fun xp : PhaseSpace => Real.exp (-(1 / 4 : ℝ) * ((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2)) := by
    ext xp; rw [d_coherent_inner_norm]; congr 1; ring
  rw [heq, d_integral_exp_2d (1 / 4) yq.1 yq.2 (by norm_num)]
  ring

/-! ### Section 2: Reproducing identity, Bargmann uniqueness, and `L^2 ≤ M / √(2π)` -/

private lemma d_reproducing_kernel_integral (xp : PhaseSpace) (t : ℝ) :
    (∫ yq : PhaseSpace, conj (coherent yq t) * d_B (coherent yq) xp) =
      (2 * Real.pi : ℂ) * conj (coherent xp t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint : Integrable (fun yq : PhaseSpace => conj (coherent yq t) * d_B (coherent yq) xp) volume := by
    have hcont : Continuous (fun yq : PhaseSpace => conj (coherent yq t) * d_B (coherent yq) xp) := by
      have h1 : Continuous (fun yq : PhaseSpace => conj (coherent yq t)) := by
        unfold coherent; fun_prop
      have h2 : Continuous (fun yq : PhaseSpace => d_B (coherent yq) xp) := by
        simp_rw [d_coherent_inner]; fun_prop
      exact h1.mul h2
    have hdom : Integrable (fun yq : PhaseSpace =>
        Real.rpow Real.pi (-(1 : ℝ) / 4) *
          Real.exp (-(1 / 4 : ℝ) * ((yq.1 - xp.1) ^ 2 + (yq.2 - xp.2) ^ 2))) volume :=
      (d_integrable_exp_2d (1 / 4) xp.1 xp.2 (by norm_num)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun yq => ?_)
    rw [norm_mul, Complex.norm_conj, d_coherent_inner_norm]
    have hle := d_coherent_norm_le yq t
    have heq : -(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4) =
        -(1 / 4 : ℝ) * ((yq.1 - xp.1) ^ 2 + (yq.2 - xp.2) ^ 2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  change (∫ yq : ℝ × ℝ, conj (coherent yq t) * d_B (coherent yq) xp ∂(volume.prod volume)) = _
  rw [integral_prod _ hint]
  have hinner_q : ∀ y : ℝ,
      (∫ q : ℝ, conj (coherent (y, q) t) * d_B (coherent (y, q)) xp) =
      ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * conj (coherent xp t) *
        Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ) := by
    intro y
    have hpt : ∀ q : ℝ,
        conj (coherent (y, q) t) * d_B (coherent (y, q)) xp =
        (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) * ((q - xp.2 : ℝ) : ℂ)) *
            Complex.exp (-((1 / 4 : ℝ) : ℂ) * ((q - xp.2 : ℝ) : ℂ) ^ 2)) := by
      intro q
      rw [d_coherent_inner]
      unfold coherent
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hexp :
          Complex.exp ((-((t - y) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((q * (t - y / 2) : ℝ) : ℂ)) *
            Complex.exp ((-(((xp.1 - y) ^ 2 + (xp.2 - q) ^ 2) / 4 : ℝ) : ℂ) +
              Complex.I * (((q * xp.1 - xp.2 * y) / 2 : ℝ) : ℂ)) =
          Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
              Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) * ((q - xp.2 : ℝ) : ℂ)) *
              Complex.exp (-((1 / 4 : ℝ) : ℂ) * ((q - xp.2 : ℝ) : ℂ) ^ 2)) := by
        simp only [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-((t - y) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((q * (t - y / 2) : ℝ) : ℂ)) *
            Complex.exp ((-(((xp.1 - y) ^ 2 + (xp.2 - q) ^ 2) / 4 : ℝ) : ℂ) +
              Complex.I * (((q * xp.1 - xp.2 * y) / 2 : ℝ) : ℂ))
            = ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              (Complex.exp ((-((t - y) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * ((q * (t - y / 2) : ℝ) : ℂ)) *
                Complex.exp ((-(((xp.1 - y) ^ 2 + (xp.2 - q) ^ 2) / 4 : ℝ) : ℂ) +
                  Complex.I * (((q * xp.1 - xp.2 * y) / 2 : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_sub_right_eq_self
        (fun s : ℝ => Complex.exp (Complex.I * ((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) * (s : ℂ)) *
          Complex.exp (-((1 / 4 : ℝ) : ℂ) * (s : ℂ) ^ 2)) xp.2,
      fourierIntegral_gaussian (by norm_num : (0 : ℝ) < ((1 / 4 : ℝ) : ℂ).re)]
    have hsqrt : ((Real.pi : ℂ) / ((1 / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      have h4 : (Real.pi : ℂ) / ((1 / 4 : ℝ) : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; field_simp
      rw [h4, hcast, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
      congr 1
      rw [Real.sqrt_mul (by norm_num)]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]
    rw [hsqrt]
    unfold coherent
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hexp2 :
        Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          Complex.exp (-((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) ^ 2 / (4 * ((1 / 4 : ℝ) : ℂ))) =
        Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
            Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          (((2 * Real.sqrt Real.pi : ℝ) : ℂ) *
            Complex.exp (-((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) ^ 2 / (4 * ((1 / 4 : ℝ) : ℂ))))
          = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            (Complex.exp ((-((t - y) ^ 2 / 2 + (xp.1 - y) ^ 2 / 4 : ℝ) : ℂ) +
              Complex.I * ((-xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
              Complex.exp (-((-(t - (xp.1 + y) / 2) : ℝ) : ℂ) ^ 2 / (4 * ((1 / 4 : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hexp2]; ring
  simp_rw [hinner_q]
  rw [integral_const_mul]
  have hy_eq : (∫ y : ℝ, Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
    have hre : (fun y : ℝ => Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ)) =
        fun y : ℝ => Complex.ofRealCLM (Real.exp (-((y - t) ^ 2))) := by
      ext y; change Complex.exp (-((y - t) ^ 2 : ℝ) : ℂ) = ((Real.exp (-((y - t) ^ 2)) : ℝ) : ℂ)
      rw [Complex.ofReal_exp]; simp
    have hint_g : Integrable (fun y : ℝ => Real.exp (-((y - t) ^ 2))) volume := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) volume := by
        simpa using integrable_exp_neg_mul_sq zero_lt_one
      simpa [sub_eq_add_neg] using h0.comp_sub_right t
    rw [hre, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_g,
      integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(y ^ 2))) t]
    have hg := integral_gaussian (1 : ℝ)
    simpa using hg
  rw [hy_eq]
  have hsq : ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) = (2 * Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hreal : 2 * Real.sqrt Real.pi * Real.sqrt Real.pi = 2 * Real.pi := by
      rw [mul_assoc, Real.mul_self_sqrt hpi.le]
    rw [hreal]
    push_cast; ring
  calc
    ((2 * Real.sqrt Real.pi : ℝ) : ℂ) * conj (coherent xp t) * (Real.sqrt Real.pi : ℂ)
        = (((2 * Real.sqrt Real.pi : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) * conj (coherent xp t) := by ring
    _ = (2 * Real.pi : ℂ) * conj (coherent xp t) := by rw [hsq]

private lemma d_B_reproducing {f : Wavefunction} (hf : MemLp f 2 volume) (xp : PhaseSpace) :
    (∫ yq : PhaseSpace, d_B f yq * d_B (coherent yq) xp) = (2 * Real.pi : ℂ) * d_B f xp := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hF_int : Integrable (fun p : PhaseSpace × ℝ =>
      (conj (coherent p.1 p.2) * f p.2) * d_B (coherent p.1) xp) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : PhaseSpace × ℝ =>
        (conj (coherent p.1 p.2) * f p.2) * d_B (coherent p.1) xp) (volume.prod volume) := by
      have hc1 : Continuous (fun p : PhaseSpace × ℝ => conj (coherent p.1 p.2)) := by
        unfold coherent; fun_prop
      have hc2 : Continuous (fun p : PhaseSpace × ℝ => d_B (coherent p.1) xp) := by
        simp_rw [d_coherent_inner]; fun_prop
      have hf_prod : AEStronglyMeasurable (fun p : PhaseSpace × ℝ => f p.2) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_snd
      exact (hc1.aestronglyMeasurable.mul hf_prod).mul hc2.aestronglyMeasurable
    have hdom1 : Integrable (fun yq : PhaseSpace =>
        Real.exp (-(1 / 8 : ℝ) * ((yq.1 - xp.1) ^ 2 + (yq.2 - xp.2) ^ 2))) volume :=
      d_integrable_exp_2d (1 / 8) xp.1 xp.2 (by norm_num)
    have hdom2 : Integrable (fun t : ℝ =>
        Real.rpow Real.pi (-(1 : ℝ) / 4) * (Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2) * ‖f t‖)) volume := by
      have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 8 : ℝ) * (t - xp.1) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right xp.1
      have hmul : Integrable (fun t : ℝ => Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2) * ‖f t‖) volume := by
        refine ((hg.add hf2).div_const 2).mono'
          ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2)).aestronglyMeasurable.mul
            hf.aestronglyMeasurable.norm)
          (Eventually.of_forall fun t => ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
        have hsq : (Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2)) ^ 2 =
            Real.exp (-(1 / 8 : ℝ) * (t - xp.1) ^ 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith [sq_nonneg (Real.exp (-(1 / 16 : ℝ) * (t - xp.1) ^ 2) - ‖f t‖)]
      exact hmul.const_mul _
    refine (hdom1.mul_prod hdom2).mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, d_coherent_norm, d_coherent_inner_norm]
    have hrp : 0 ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_nonneg hpi.le _
    have hexp :
        Real.exp (-((p.2 - p.1.1) ^ 2) / 2) * Real.exp (-(((xp.1 - p.1.1) ^ 2 + (xp.2 - p.1.2) ^ 2) / 4)) ≤
        Real.exp (-(1 / 8 : ℝ) * ((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2)) *
          Real.exp (-(1 / 16 : ℝ) * (p.2 - xp.1) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri : (p.2 - xp.1) ^ 2 ≤ 2 * (p.2 - p.1.1) ^ 2 + 2 * (p.1.1 - xp.1) ^ 2 := by
        nlinarith [sq_nonneg ((p.2 - p.1.1) - (p.1.1 - xp.1))]
      nlinarith [sq_nonneg (p.2 - p.1.1), sq_nonneg (p.1.1 - xp.1), sq_nonneg (p.1.2 - xp.2)]
    have hmul_le := mul_le_mul_of_nonneg_left hexp (mul_nonneg hrp (norm_nonneg (f p.2)))
    linarith [show Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((p.2 - p.1.1) ^ 2) / 2) * ‖f p.2‖ *
        Real.exp (-(((xp.1 - p.1.1) ^ 2 + (xp.2 - p.1.2) ^ 2) / 4)) =
        (Real.rpow Real.pi (-(1 : ℝ) / 4) * ‖f p.2‖) *
        (Real.exp (-((p.2 - p.1.1) ^ 2) / 2) * Real.exp (-(((xp.1 - p.1.1) ^ 2 + (xp.2 - p.1.2) ^ 2) / 4))) by ring,
      show Real.exp (-(1 / 8 : ℝ) * ((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2)) *
        (Real.rpow Real.pi (-(1 : ℝ) / 4) * (Real.exp (-(1 / 16 : ℝ) * (p.2 - xp.1) ^ 2) * ‖f p.2‖)) =
        (Real.rpow Real.pi (-(1 : ℝ) / 4) * ‖f p.2‖) *
        (Real.exp (-(1 / 8 : ℝ) * ((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2)) *
          Real.exp (-(1 / 16 : ℝ) * (p.2 - xp.1) ^ 2)) by ring]
  have h1 : (∫ yq : PhaseSpace, d_B f yq * d_B (coherent yq) xp) =
      ∫ yq : PhaseSpace, ∫ t : ℝ, (conj (coherent yq t) * f t) * d_B (coherent yq) xp := by
    congr 1; ext yq
    unfold d_B
    rw [integral_mul_const]
  rw [h1, integral_integral_swap hF_int]
  have h2 : ∀ t : ℝ,
      (∫ yq : PhaseSpace, (conj (coherent yq t) * f t) * d_B (coherent yq) xp) =
      (2 * Real.pi : ℂ) * (conj (coherent xp t) * f t) := by
    intro t
    have hrearr : (fun yq : PhaseSpace => (conj (coherent yq t) * f t) * d_B (coherent yq) xp) =
        fun yq : PhaseSpace => f t * (conj (coherent yq t) * d_B (coherent yq) xp) := by
      ext yq; ring
    rw [hrearr, integral_const_mul, d_reproducing_kernel_integral]
    ring
  simp_rw [h2]
  rw [integral_const_mul]
  rfl

private lemma d_ae_eq_zero_of_B_eq_zero {h : Wavefunction} (hh : MemLp h 2 volume)
    (hB : ∀ xp : PhaseSpace, d_B h xp = 0) :
    h =ᵐ[volume] 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let k : ℝ → ℂ := fun t => Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) * h t
  have hk_int : Integrable k volume := by
    have hh2 : Integrable (fun t : ℝ => ‖h t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
    have hg : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
      simpa using integrable_exp_neg_mul_sq zero_lt_one
    refine ((hg.add hh2).div_const 2).mono'
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)).aestronglyMeasurable.mul
        hh.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    dsimp only [k, Pi.add_apply]
    rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
    have hsq : (Real.exp (-((t ^ 2) / 2))) ^ 2 = Real.exp (-(t ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-((t ^ 2) / 2)) - ‖h t‖)]
  -- Step 1: 𝓕 k = 0 everywhere
  have hFk_zero : ∀ u : ℝ, 𝓕 k u = 0 := by
    intro u
    have h0 := hB (0, 2 * Real.pi * u)
    unfold d_B at h0
    have heq : (fun t : ℝ => conj (coherent (0, 2 * Real.pi * u) t) * h t) =
        fun t : ℝ => ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          (Real.fourierChar (-⟪t, u⟫) • k t) := by
      ext t
      unfold coherent
      simp only [k, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
        Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      have hphase :
          Complex.exp (-Complex.I * (((2 * Real.pi * u) * (t - 0 / 2) : ℝ) : ℂ)) =
          Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) := by
        congr 1; push_cast; ring
      rw [sub_zero, hphase]
      ring
    rw [heq, integral_const_mul] at h0
    have hrp_ne : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpi _).ne'
    have hint0 : (∫ t : ℝ, Real.fourierChar (-⟪t, u⟫) • k t) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hrp_ne
    exact hint0
  -- Step 2: Gaussian convolution of k is identically 0 for every c > 0 and v : ℝ
  have hconv_zero : ∀ (c : ℝ), 0 < c → ∀ v : ℝ,
      (∫ w : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w) = 0 := by
    intro c hc v
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hJ : Integrable (fun u : ℝ =>
        Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using hc_inv_pos) _ _
    have hflip :
        (∫ w : ℝ,
          𝓕 (fun u : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w • k w) =
        ∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) • 𝓕 k u := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hJ hk_int)
    have hzero_lhs :
        (∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) •
          𝓕 k u) = 0 := by
      simp_rw [hFk_zero, smul_zero, integral_zero]
    have hpt : ∀ w : ℝ,
        𝓕 (fun u : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w =
        (Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2) := by
      intro w
      rw [fourier_gaussian_innerProductSpace' (by simpa using hc_inv_pos)]
      congr 1
      · simp
      · congr 1; simp; ring
    have hEq : (∫ w : ℝ,
        ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w) =
        ∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) •
          𝓕 k u := by
      simp_rw [← hpt]
      exact hflip
    rw [hEq, hzero_lhs]
  -- Step 3: For every compact set K, ∫ w in K, k w = 0
  have hK_zero : ∀ K : Set ℝ, IsCompact K → (∫ w in K, k w) = 0 := by
    intro K hK
    by_cases hKne : K.Nonempty
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      have hR_nn : 0 ≤ max R 0 := le_max_right R 0
      set R0 : ℝ := max R 0
      let η : ℕ → ℝ → ℂ := fun n v => ((max (0 : ℝ) (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist v K) : ℝ) : ℂ)
      have hη_cont : ∀ n : ℕ, Continuous (η n) := fun n => by
        unfold η
        exact Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K))))
      have hη_norm_le : ∀ n : ℕ, ∀ v : ℝ, ‖η n v‖ ≤ 1 := by
        intro n v
        dsimp only [η]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        apply max_le zero_le_one
        have hd : 0 ≤ Metric.infDist v K := Metric.infDist_nonneg
        have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hη_supp : ∀ n : ℕ, ∀ v : ℝ, R0 + 1 < |v| → η n v = 0 := by
        intro n v hv
        dsimp only [η]
        have hinf : 1 ≤ Metric.infDist v K := by
          rw [Metric.le_infDist hKne]
          intro y hy
          have hyR : |y| ≤ R0 := by
            have h1 : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hy)
            rw [Real.dist_eq, sub_zero] at h1
            exact h1.trans (le_max_left R 0)
          rw [Real.dist_eq]
          have htri : |v| - |y| ≤ |v - y| := abs_sub_abs_le_abs_sub v y
          linarith
        have hle0 : 1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist v K ≤ 0 := by
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
          nlinarith
        rw [max_eq_left hle0, Complex.ofReal_zero]
      have hη_int : ∀ n : ℕ, Integrable (η n) volume := by
        intro n
        have hdom : Integrable ((Icc (-(R0 + 1)) (R0 + 1)).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
          rw [integrable_indicator_iff measurableSet_Icc]
          exact integrableOn_const (by simp)
        refine hdom.mono' (hη_cont n).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        by_cases hv : v ∈ Icc (-(R0 + 1)) (R0 + 1)
        · rw [Set.indicator_of_mem hv]; exact hη_norm_le n v
        · rw [Set.indicator_of_notMem hv]
          have hgt : R0 + 1 < |v| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
            rcases hv with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hη_supp n v hgt, norm_zero]
      -- Step 3a: For each n, ∫ w, η n w * k w = 0 via Fubini with Gaussian kernel and c → ∞
      have hη_k_zero : ∀ n : ℕ, (∫ w : ℝ, η n w * k w) = 0 := by
        intro n
        -- Helper: for c > 0, Gaussian kernel as a real nonnegative function with integral 1
        have hGc_norm : ∀ (c : ℝ), 0 < c → ∀ v w : ℝ,
            ‖(Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)‖ =
            Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
          intro c hc v w
          have hfr : (Module.finrank ℝ ℝ : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) := by simp
          rw [hfr, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cpow (by positivity),
            Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
            Complex.norm_exp]
          congr 2
          have hre : (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2).re =
              -(Real.pi ^ 2 * c) * (v - w) ^ 2 := by
            have hcast : -(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2 =
                ((-(Real.pi ^ 2 * c) * (v - w) ^ 2 : ℝ) : ℂ) := by
              rw [Real.norm_eq_abs, ← Complex.ofReal_pow |v - w|, sq_abs]; push_cast; ring
            rw [hcast, Complex.ofReal_re]
          exact hre
        have hGc_int : ∀ (c : ℝ), 0 < c → ∀ w : ℝ,
            (∫ v : ℝ, Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) = 1 := by
          intro c hc w
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(Real.pi ^ 2 * c) * s ^ 2)) w,
            integral_gaussian (Real.pi ^ 2 * c)]
          rw [← Real.sqrt_mul (by positivity)]
          have h1 : Real.pi * c * (Real.pi / (Real.pi ^ 2 * c)) = 1 := by field_simp
          rw [h1, Real.sqrt_one]
        have hswap : ∀ c : ℝ, 0 < c →
            (∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v)) = 0 := by
          intro c hc
          have hpair_int : Integrable (fun p : ℝ × ℝ =>
              η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2))
              (volume.prod volume) := by
            have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
                η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2))
                (volume.prod volume) := by
              have h1 : Continuous (fun p : ℝ × ℝ => η n p.1) := (hη_cont n).comp continuous_fst
              have h2 : Continuous (fun p : ℝ × ℝ =>
                  (Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                    Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) := by
                have hnorm_c : Continuous (fun p : ℝ × ℝ => (‖p.1 - p.2‖ : ℂ)) :=
                  Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))
                exact continuous_const.mul (Complex.continuous_exp.comp
                  ((continuous_const.mul (hnorm_c.pow 2))))
              exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.smul hk_int.aestronglyMeasurable.comp_snd)
            refine ⟨hmeas, ?_⟩
            rw [HasFiniteIntegral]
            have hle : ∀ p : ℝ × ℝ,
                ‖η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2)‖ₑ ≤
                ENNReal.ofReal ((Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) * ‖k p.2‖) := by
              intro p
              rw [← ofReal_norm]
              apply ENNReal.ofReal_le_ofReal
              rw [norm_mul, norm_smul, hGc_norm c hc p.1 p.2]
              have h1 := hη_norm_le n p.1
              have hnn : 0 ≤ Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2) * ‖k p.2‖ := by
                positivity
              nlinarith
            refine lt_of_le_of_lt (lintegral_mono hle) ?_
            have hm_rhs : AEMeasurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal ((Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) * ‖k p.2‖))
                (volume.prod volume) := by
              have hc' : Continuous (fun p : ℝ × ℝ =>
                  Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) := by fun_prop
              exact (hc'.measurable.aemeasurable.mul hk_int.aestronglyMeasurable.norm.aemeasurable.comp_snd).ennreal_ofReal
            rw [lintegral_prod_symm _ hm_rhs]
            have hinner : ∀ w : ℝ,
                (∫⁻ v : ℝ, ENNReal.ofReal ((Real.sqrt (Real.pi * c) *
                  Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) * ‖k w‖)) = ENNReal.ofReal ‖k w‖ := by
              intro w
              have hint_v : Integrable (fun v : ℝ =>
                  (Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) * ‖k w‖) volume := by
                have hg0 : Integrable (fun v : ℝ => Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                  simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_right w
                exact (hg0.const_mul _).mul_const _
              rw [← ofReal_integral_eq_lintegral_ofReal hint_v (Eventually.of_forall fun _ => by positivity),
                integral_mul_const, hGc_int c hc w, one_mul]
            simp_rw [hinner]
            rw [← ofReal_integral_eq_lintegral_ofReal hk_int.norm (Eventually.of_forall fun _ => norm_nonneg _)]
            exact ENNReal.ofReal_lt_top
          have h0_v : (∫ v : ℝ, ∫ w : ℝ,
              η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) = 0 := by
            have hinner0 : ∀ v : ℝ,
                (∫ w : ℝ, η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) = 0 := by
              intro v
              rw [integral_const_mul, hconv_zero c hc v, mul_zero]
            simp_rw [hinner0, integral_zero]
          rw [integral_integral_swap hpair_int] at h0_v
          have hrearr : (fun w : ℝ => ∫ v : ℝ,
              η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) =
              fun w : ℝ => k w * (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
            ext w
            rw [← integral_const_mul]
            congr 1; ext v
            rw [norm_sub_rev v w, smul_eq_mul, smul_eq_mul]
            ring
          rwa [hrearr] at h0_v
        have htend : Tendsto (fun c : ℝ =>
            ∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v))
            atTop (𝓝 (∫ w : ℝ, k w * η n w)) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖k w‖) ?_ ?_ hk_int.norm ?_
          · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
            have hc' : 0 < c := hc
            have hcont_c : Continuous (fun w : ℝ =>
                ∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
              refine continuous_of_dominated (bound := fun v : ℝ => Real.sqrt (Real.pi * c) * ‖η n v‖) ?_ ?_ ?_ ?_
              · intro w
                have hc1 : Continuous (fun v : ℝ =>
                    ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                      Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
                  have hnorm_c : Continuous (fun v : ℝ => (‖w - v‖ : ℂ)) :=
                    Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_const.sub continuous_id))
                  exact (continuous_const.mul (Complex.continuous_exp.comp
                    (continuous_const.mul (hnorm_c.pow 2)))).smul (hη_cont n)
                exact hc1.aestronglyMeasurable
              · intro w
                refine Eventually.of_forall fun v => ?_
                rw [norm_smul, hGc_norm c hc' w v]
                have hpc : 0 ≤ Real.pi ^ 2 * c := by positivity
                have hexp1 : Real.exp (-(Real.pi ^ 2 * c) * (w - v) ^ 2) ≤ 1 := by
                  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (w - v)]
                have hprod_nn : 0 ≤ Real.sqrt (Real.pi * c) * ‖η n v‖ := by positivity
                nlinarith
              · exact (hη_int n).norm.const_mul _
              · refine Eventually.of_forall fun v => ?_
                have hnorm_c : Continuous (fun w : ℝ => (‖w - v‖ : ℂ)) :=
                  Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_id.sub continuous_const))
                exact (continuous_const.mul (Complex.continuous_exp.comp
                  (continuous_const.mul (hnorm_c.pow 2)))).smul continuous_const
            exact hk_int.aestronglyMeasurable.mul hcont_c.aestronglyMeasurable
          · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
            have hc' : 0 < c := hc
            refine Eventually.of_forall fun w => ?_
            rw [norm_mul]
            have hle1 : ‖∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖ ≤ 1 := by
              have hint_b : Integrable (fun v : ℝ =>
                  Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                have hg0 : Integrable (fun v : ℝ => Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                  simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_right w
                exact hg0.const_mul _
              calc
                ‖∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                    Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖
                    ≤ ∫ v : ℝ, ‖((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖ :=
                      norm_integral_le_integral_norm _
                _ ≤ ∫ v : ℝ, Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
                      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_b
                        (Eventually.of_forall fun v => ?_)
                      dsimp only
                      rw [norm_smul, hGc_norm c hc' w v]
                      have hsq : (w - v) ^ 2 = (v - w) ^ 2 := by ring
                      rw [hsq]
                      have h1 := hη_norm_le n v
                      have hpos_g : 0 ≤ Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
                        positivity
                      nlinarith
                _ = 1 := hGc_int c hc' w
            nlinarith [norm_nonneg (k w)]
          · refine Eventually.of_forall fun w => ?_
            have ht := Real.tendsto_integral_gaussian_smul' (hη_int n) (hη_cont n).continuousAt (v := w)
            exact tendsto_const_nhds.mul ht
        have htend0 : Tendsto (fun c : ℝ =>
            ∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v))
            atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
          exact (hswap c hc).symm
        have heq0 : (∫ w : ℝ, k w * η n w) = 0 := tendsto_nhds_unique htend htend0
        have hcomm : (fun w : ℝ => η n w * k w) = fun w : ℝ => k w * η n w := by ext w; ring
        rw [hcomm, heq0]
      -- Step 3b: Let n → ∞ to get ∫ w in K, k w = 0
      have htend_K : Tendsto (fun n : ℕ => ∫ w : ℝ, η n w * k w) atTop
          (𝓝 (∫ w : ℝ, K.indicator k w)) := by
        refine tendsto_integral_of_dominated_convergence (fun w => ‖k w‖) ?_ hk_int.norm ?_ ?_
        · intro n
          exact (hη_cont n).aestronglyMeasurable.mul hk_int.aestronglyMeasurable
        · intro n
          refine Eventually.of_forall fun w => ?_
          rw [norm_mul]
          nlinarith [hη_norm_le n w, norm_nonneg (k w)]
        · refine Eventually.of_forall fun w => ?_
          by_cases hw : w ∈ K
          · rw [Set.indicator_of_mem hw]
            have hconst : ∀ n : ℕ, η n w * k w = k w := by
              intro n
              dsimp only [η]
              rw [Metric.infDist_zero_of_mem hw, mul_zero, sub_zero, max_eq_right zero_le_one,
                Complex.ofReal_one, one_mul]
            simp_rw [hconst]
            exact tendsto_const_nhds
          · rw [Set.indicator_of_notMem hw]
            have hd_pos : 0 < Metric.infDist w K := (hK.isClosed.notMem_iff_infDist_pos hKne).mp hw
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist w K)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ici_mem_atTop N] with n hn
            dsimp only [η]
            have hn_gt : 1 / Metric.infDist w K < ((n + 1 : ℕ) : ℝ) := by
              have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              push_cast; linarith
            have hmul_gt : 1 < ((n + 1 : ℕ) : ℝ) * Metric.infDist w K := (div_lt_iff₀ hd_pos).mp hn_gt
            rw [max_eq_left (by linarith), Complex.ofReal_zero, zero_mul]
      have htend_K0 : Tendsto (fun n : ℕ => ∫ w : ℝ, η n w * k w) atTop (𝓝 0) := by
        simp_rw [hη_k_zero]; exact tendsto_const_nhds
      have hset : (∫ w : ℝ, K.indicator k w) = 0 := tendsto_nhds_unique htend_K htend_K0
      rwa [integral_indicator hK.measurableSet] at hset
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, setIntegral_empty]
  -- Step 4: Conclude k =ᵐ 0, hence h =ᵐ 0
  have hk_ae : k =ᵐ[volume] 0 := ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hk_int hK_zero
  filter_upwards [hk_ae] with t ht
  dsimp only [k, Pi.zero_apply] at ht ⊢
  exact (mul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _)

private lemma d_coherent_synthesis (F : PhaseSpace → ℂ) (hF : Integrable F volume) :
    let g : Wavefunction := fun t => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F yq * coherent yq t
    MemLp g 2 volume ∧
      (∫ t : ℝ, Complex.normSq (g t)) ≤ (∫ yq : PhaseSpace, ‖F yq‖) ^ 2 / (2 * Real.pi) ^ 2 ∧
      ∀ xp : PhaseSpace, d_B g xp = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F yq * d_B (coherent yq) xp := by
  dsimp only
  set g : Wavefunction := fun t => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F yq * coherent yq t
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrp_nn : 0 ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_nonneg hpi.le _
  have hg_cont : Continuous g := by
    have hinner : Continuous (fun t : ℝ => ∫ yq : PhaseSpace, F yq * coherent yq t) := by
      refine continuous_of_dominated (bound := fun yq : PhaseSpace => ‖F yq‖ * Real.rpow Real.pi (-(1 : ℝ) / 4))
        ?_ ?_ (hF.norm.mul_const _) ?_
      · intro t
        have hc : Continuous (fun yq : PhaseSpace => coherent yq t) := by unfold coherent; fun_prop
        exact hF.aestronglyMeasurable.mul hc.aestronglyMeasurable
      · intro t
        refine Eventually.of_forall fun yq => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (d_coherent_norm_le yq t) (norm_nonneg _)
      · refine Eventually.of_forall fun yq => continuous_const.mul (d_coherent_continuous yq)
    exact continuous_const.mul hinner
  -- L^2 bound via Tonelli on ‖g t‖^2
  have hl2_lintegral :
      (∫⁻ t : ℝ, ENNReal.ofReal (‖g t‖ ^ 2)) ≤
        ENNReal.ofReal ((∫ yq : PhaseSpace, ‖F yq‖) ^ 2 / (2 * Real.pi) ^ 2) := by
    have hpt_le : ∀ t : ℝ,
        ENNReal.ofReal (‖g t‖ ^ 2) ≤
          ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ∫⁻ p : PhaseSpace × PhaseSpace,
              ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) := by
      intro t
      have hgt_le : ‖g t‖ ≤ (2 * Real.pi)⁻¹ * ∫ yq : PhaseSpace, ‖F yq‖ * ‖coherent yq t‖ := by
        dsimp only [g]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        gcongr
        calc
          ‖∫ yq : PhaseSpace, F yq * coherent yq t‖
              ≤ ∫ yq : PhaseSpace, ‖F yq * coherent yq t‖ := norm_integral_le_integral_norm _
          _ = ∫ yq : PhaseSpace, ‖F yq‖ * ‖coherent yq t‖ := by simp_rw [norm_mul]
      have hsq_le : ‖g t‖ ^ 2 ≤
          ((2 * Real.pi) ^ 2)⁻¹ * (∫ yq : PhaseSpace, ‖F yq‖ * ‖coherent yq t‖) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg (g t)) hgt_le 2
        rw [mul_pow, inv_pow] at h1
        exact h1
      have hint_Fc : Integrable (fun yq : PhaseSpace => ‖F yq‖ * ‖coherent yq t‖) volume := by
        have hc : Continuous (fun yq : PhaseSpace => ‖coherent yq t‖) := by
          simp_rw [d_coherent_norm]; fun_prop
        refine (hF.norm.mul_const (Real.rpow Real.pi (-(1 : ℝ) / 4))).mono'
          (hF.aestronglyMeasurable.norm.mul hc.aestronglyMeasurable)
          (Eventually.of_forall fun yq => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (d_coherent_norm_le yq t) (norm_nonneg _)
      have hsq_prod : (∫ yq : PhaseSpace, ‖F yq‖ * ‖coherent yq t‖) ^ 2 =
          ∫ p : PhaseSpace × PhaseSpace, ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖) := by
        rw [sq, ← integral_prod_mul]
        congr 1; ext p; ring
      have hint_prod : Integrable (fun p : PhaseSpace × PhaseSpace =>
          ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) volume := by
        have hmul : Integrable (fun p : PhaseSpace × PhaseSpace =>
            (‖F p.1‖ * ‖coherent p.1 t‖) * (‖F p.2‖ * ‖coherent p.2 t‖)) volume :=
          hint_Fc.mul_prod hint_Fc
        have heq : (fun p : PhaseSpace × PhaseSpace =>
            (‖F p.1‖ * ‖coherent p.1 t‖) * (‖F p.2‖ * ‖coherent p.2 t‖)) =
            fun p : PhaseSpace × PhaseSpace =>
              ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖) := by ext p; ring
        rwa [heq] at hmul
      calc
        ENNReal.ofReal (‖g t‖ ^ 2)
            ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹ *
                ∫ p : PhaseSpace × PhaseSpace, ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) := by
              apply ENNReal.ofReal_le_ofReal
              rwa [← hsq_prod]
        _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
              ENNReal.ofReal (∫ p : PhaseSpace × PhaseSpace,
                ‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) :=
              ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
              ∫⁻ p : PhaseSpace × PhaseSpace,
                ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint_prod (Eventually.of_forall fun _ => by positivity)]
    have hm_3 : AEMeasurable (fun q : ℝ × (PhaseSpace × PhaseSpace) =>
        ENNReal.ofReal (‖F q.2.1‖ * ‖F q.2.2‖ * (‖coherent q.2.1 q.1‖ * ‖coherent q.2.2 q.1‖)))
        (volume.prod (volume.prod volume)) := by
      have hf1 : AEMeasurable (fun q : ℝ × (PhaseSpace × PhaseSpace) => ‖F q.2.1‖)
          (volume.prod (volume.prod volume)) :=
        hF.aestronglyMeasurable.norm.aemeasurable.comp_fst.comp_snd
      have hf2 : AEMeasurable (fun q : ℝ × (PhaseSpace × PhaseSpace) => ‖F q.2.2‖)
          (volume.prod (volume.prod volume)) :=
        hF.aestronglyMeasurable.norm.aemeasurable.comp_snd.comp_snd
      have hc : Continuous (fun q : ℝ × (PhaseSpace × PhaseSpace) =>
          ‖coherent q.2.1 q.1‖ * ‖coherent q.2.2 q.1‖) := by
        simp_rw [d_coherent_norm]; fun_prop
      exact ((hf1.mul hf2).mul hc.measurable.aemeasurable).ennreal_ofReal
    have hcoh_int_le : ∀ p : PhaseSpace × PhaseSpace,
        (∫⁻ t : ℝ, ENNReal.ofReal (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) ≤ 1 := by
      intro p
      have hpt : (fun t : ℝ => ‖coherent p.1 t‖ * ‖coherent p.2 t‖) =
          fun t : ℝ => ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((p.1.1 - p.2.1) ^ 2 / 4))) *
            Real.exp (-((t - (p.1.1 + p.2.1) / 2) ^ 2)) := by
        ext t
        rw [d_coherent_norm, d_coherent_norm]
        have hrp2 : Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.rpow Real.pi (-(1 : ℝ) / 4) =
            (Real.sqrt Real.pi)⁻¹ := by
          rw [← sq, d_rpow_neg_quarter_sq]
        calc
          Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((t - p.1.1) ^ 2) / 2) *
              (Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((t - p.2.1) ^ 2) / 2))
              = (Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.rpow Real.pi (-(1 : ℝ) / 4)) *
                (Real.exp (-((t - p.1.1) ^ 2) / 2) * Real.exp (-((t - p.2.1) ^ 2) / 2)) := by ring
          _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (-((p.1.1 - p.2.1) ^ 2 / 4) + -((t - (p.1.1 + p.2.1) / 2) ^ 2)) := by
                rw [hrp2, ← Real.exp_add]; congr 2; ring
          _ = _ := by rw [Real.exp_add]; ring
      have hint_t : Integrable (fun t : ℝ => ‖coherent p.1 t‖ * ‖coherent p.2 t‖) volume := by
        rw [hpt]
        have hg0 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
          simpa using integrable_exp_neg_mul_sq zero_lt_one
        have hg1 : Integrable (fun t : ℝ => Real.exp (-((t - (p.1.1 + p.2.1) / 2) ^ 2))) volume := by
          simpa [sub_eq_add_neg] using hg0.comp_sub_right ((p.1.1 + p.2.1) / 2)
        exact hg1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ => by positivity),
        hpt, integral_const_mul,
        integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(s ^ 2))) ((p.1.1 + p.2.1) / 2)]
      have hg1 : (∫ s : ℝ, Real.exp (-(s ^ 2))) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hg1]
      have hval : (Real.sqrt Real.pi)⁻¹ * Real.exp (-((p.1.1 - p.2.1) ^ 2 / 4)) * Real.sqrt Real.pi =
          Real.exp (-((p.1.1 - p.2.1) ^ 2 / 4)) := by
        have hne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
        field_simp [hne]
      rw [hval, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg (p.1.1 - p.2.1)]
    calc
      (∫⁻ t : ℝ, ENNReal.ofReal (‖g t‖ ^ 2))
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
              ∫⁻ p : PhaseSpace × PhaseSpace,
                ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) :=
            lintegral_mono hpt_le
      _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ∫⁻ t : ℝ, ∫⁻ p : PhaseSpace × PhaseSpace,
              ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) :=
            lintegral_const_mul' _ _ (by simp)
      _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ∫⁻ p : PhaseSpace × PhaseSpace, ∫⁻ t : ℝ,
              ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) := by
            rw [lintegral_lintegral_swap hm_3]
      _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ∫⁻ p : PhaseSpace × PhaseSpace, ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono fun p => ?_) zero_le
            have hsplit : ∀ t : ℝ,
                ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖ * (‖coherent p.1 t‖ * ‖coherent p.2 t‖)) =
                ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) * ENNReal.ofReal (‖coherent p.1 t‖ * ‖coherent p.2 t‖) :=
              fun t => ENNReal.ofReal_mul (by positivity)
            simp_rw [hsplit]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            calc
              ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) *
                  ∫⁻ t : ℝ, ENNReal.ofReal (‖coherent p.1 t‖ * ‖coherent p.2 t‖)
                  ≤ ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) * 1 := mul_le_mul_of_nonneg_left (hcoh_int_le p) zero_le
              _ = ENNReal.ofReal (‖F p.1‖ * ‖F p.2‖) := mul_one _
      _ = ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
            ENNReal.ofReal ((∫ yq : PhaseSpace, ‖F yq‖) ^ 2) := by
            have hFprod : Integrable (fun p : PhaseSpace × PhaseSpace => ‖F p.1‖ * ‖F p.2‖)
                volume := hF.norm.mul_prod hF.norm
            rw [← ofReal_integral_eq_lintegral_ofReal hFprod (Eventually.of_forall fun _ => by positivity),
              Measure.volume_eq_prod,
              integral_prod_mul (f := fun yq : PhaseSpace => ‖F yq‖) (g := fun yq : PhaseSpace => ‖F yq‖), ← sq]
      _ = ENNReal.ofReal ((∫ yq : PhaseSpace, ‖F yq‖) ^ 2 / (2 * Real.pi) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  have hg_sq_int : Integrable (fun t : ℝ => ‖g t‖ ^ 2) volume := by
    refine ⟨(hg_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ t : ℝ, ‖‖g t‖ ^ 2‖ₑ) = ∫⁻ t : ℝ, ENNReal.ofReal (‖g t‖ ^ 2) :=
      lintegral_congr fun t => Real.enorm_eq_ofReal (sq_nonneg _)
    rw [heq]
    exact lt_of_le_of_lt hl2_lintegral ENNReal.ofReal_lt_top
  have hg_memLp : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).2 hg_sq_int
  have hg_l2_le : (∫ t : ℝ, Complex.normSq (g t)) ≤ (∫ yq : PhaseSpace, ‖F yq‖) ^ 2 / (2 * Real.pi) ^ 2 := by
    simp_rw [Complex.normSq_eq_norm_sq]
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hg_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hl2_lintegral
  refine ⟨hg_memLp, hg_l2_le, fun xp => ?_⟩
  -- Compute d_B g xp by Fubini
  have hpair : Integrable (fun p : ℝ × PhaseSpace =>
      conj (coherent xp p.1) * (F p.2 * coherent p.2 p.1)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × PhaseSpace =>
        conj (coherent xp p.1) * (F p.2 * coherent p.2 p.1)) (volume.prod volume) := by
      have hc1 : Continuous (fun p : ℝ × PhaseSpace => conj (coherent xp p.1)) :=
        (Complex.continuous_conj.comp (d_coherent_continuous xp)).comp continuous_fst
      have hc2 : Continuous (fun p : ℝ × PhaseSpace => coherent p.2 p.1) := by unfold coherent; fun_prop
      exact hc1.aestronglyMeasurable.mul (hF.aestronglyMeasurable.comp_snd.mul hc2.aestronglyMeasurable)
    have hdom1 : Integrable (fun t : ℝ => ‖coherent xp t‖) volume := by
      simp_rw [d_coherent_norm]
      have hg0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - xp.1) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right xp.1
      have heq : (fun t : ℝ => Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((t - xp.1) ^ 2) / 2)) =
          fun t : ℝ => Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * (t - xp.1) ^ 2) := by
        ext t; congr 2; ring
      rw [heq]; exact hg0.const_mul _
    have hdom2 : Integrable (fun yq : PhaseSpace => ‖F yq‖ * Real.rpow Real.pi (-(1 : ℝ) / 4)) volume :=
      hF.norm.mul_const _
    refine (hdom1.mul_prod hdom2).mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d_coherent_norm_le p.2 p.1) (norm_nonneg _)) (norm_nonneg _)
  unfold d_B
  have h1 : (fun t : ℝ => conj (coherent xp t) * g t) =
      fun t : ℝ => ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ yq : PhaseSpace, conj (coherent xp t) * (F yq * coherent yq t) := by
    ext t
    dsimp only [g]
    rw [← mul_assoc, mul_comm (conj (coherent xp t)), mul_assoc, ← integral_const_mul]
  rw [h1, integral_const_mul, integral_integral_swap hpair]
  congr 1
  congr 1; ext yq
  have hrearr : (fun t : ℝ => conj (coherent xp t) * (F yq * coherent yq t)) =
      fun t : ℝ => F yq * (conj (coherent xp t) * coherent yq t) := by ext t; ring
  rw [hrearr, integral_const_mul]

private lemma d_l2_norm_le_of_B_integrable {f : Wavefunction} (hf : MemLp f 2 volume)
    (hBf : Integrable (d_B f) volume) :
    (∫ t : ℝ, Complex.normSq (f t)) ≤ (∫ yq : PhaseSpace, ‖d_B f yq‖) ^ 2 / (2 * Real.pi) ^ 2 := by
  set g : Wavefunction := fun t => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, d_B f yq * coherent yq t
  rcases d_coherent_synthesis (d_B f) hBf with ⟨hg_mem, hg_l2, hg_B⟩
  have hB_diff : ∀ xp : PhaseSpace, d_B (fun t => f t - g t) xp = 0 := by
    intro xp
    rw [d_B_sub hf hg_mem xp, hg_B xp, d_B_reproducing hf xp]
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hinv : (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((2 * Real.pi : ℂ) * d_B f xp)) = d_B f xp := by
      push_cast; field_simp [h2pi_ne]
    rw [hinv, sub_self]
  have hae : (fun t => f t - g t) =ᵐ[volume] 0 := d_ae_eq_zero_of_B_eq_zero (hf.sub hg_mem) hB_diff
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [hae] with t ht
    exact sub_eq_zero.mp ht
  have hns : (fun t : ℝ => Complex.normSq (f t)) =ᵐ[volume] (fun t : ℝ => Complex.normSq (g t)) :=
    hfg.mono fun t ht => by dsimp only; rw [ht]
  rw [integral_congr_ae hns]
  exact hg_l2


private def d_IsPolyGauss (φ : Wavefunction) : Prop :=
  ∃ (N : ℕ) (c : ℕ → ℂ), ∀ t : ℝ,
    φ t = (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)

private lemma d_IsPolyGauss_zero : d_IsPolyGauss (fun _ : ℝ => (0 : ℂ)) :=
  ⟨0, fun _ => 0, fun _ => by simp⟩

private lemma d_IsPolyGauss_const_mul (a : ℂ) {φ : Wavefunction} (hφ : d_IsPolyGauss φ) :
    d_IsPolyGauss (fun t => a * φ t) := by
  rcases hφ with ⟨N, c, hc⟩
  refine ⟨N, fun k => a * c k, fun t => ?_⟩
  dsimp only
  rw [hc t, ← mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => by ring

private lemma d_IsPolyGauss_add {φ1 φ2 : Wavefunction}
    (h1 : d_IsPolyGauss φ1) (h2 : d_IsPolyGauss φ2) :
    d_IsPolyGauss (fun t => φ1 t + φ2 t) := by
  rcases h1 with ⟨N1, c1, hc1⟩
  rcases h2 with ⟨N2, c2, hc2⟩
  refine ⟨max N1 N2, fun k => (if k < N1 then c1 k else 0) + (if k < N2 then c2 k else 0), fun t => ?_⟩
  dsimp only
  rw [hc1 t, hc2 t, ← add_mul]
  congr 1
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hs1 : (∑ k ∈ Finset.range (max N1 N2), (if k < N1 then c1 k else 0) * (t : ℂ) ^ k) =
      ∑ k ∈ Finset.range N1, c1 k * (t : ℂ) ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left N1 N2))]
    · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
    · intro k _ hk; simp [Finset.mem_range.not.mp hk]
  have hs2 : (∑ k ∈ Finset.range (max N1 N2), (if k < N2 then c2 k else 0) * (t : ℂ) ^ k) =
      ∑ k ∈ Finset.range N2, c2 k * (t : ℂ) ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right N1 N2))]
    · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
    · intro k _ hk; simp [Finset.mem_range.not.mp hk]
  rw [hs1, hs2]

private lemma d_IsPolyGauss_sum {ι : Type*} (s : Finset ι) (g : ι → Wavefunction)
    (hg : ∀ i ∈ s, d_IsPolyGauss (g i)) :
    d_IsPolyGauss (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d_IsPolyGauss_zero
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact d_IsPolyGauss_add h1 h2

private lemma d_pow_mul_exp_le (k : ℕ) (a : ℝ) (ha : 0 < a) (t : ℝ) :
    |t| ^ k * Real.exp (-a * t ^ 2) ≤ (k.factorial : ℝ) * Real.exp (1 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2) := by
  have h1 : |t| ^ k / (k.factorial : ℝ) ≤ Real.exp |t| := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : |t| ^ k ≤ (k.factorial : ℝ) * Real.exp |t| := by
    rw [mul_comm]; exact (div_le_iff₀ hfac).mp h1
  have h3 : |t| - a * t ^ 2 ≤ 1 / (2 * a) - (a / 2) * t ^ 2 := by
    have hsq : (Real.sqrt (a / 2) * |t| - 1 / (2 * Real.sqrt (a / 2))) ^ 2 ≥ 0 := sq_nonneg _
    have hsq2 : (Real.sqrt (a / 2) * |t|) ^ 2 = (a / 2) * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    have hsq3 : (1 / (2 * Real.sqrt (a / 2))) ^ 2 = 1 / (2 * a) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have hcross : 2 * (Real.sqrt (a / 2) * |t|) * (1 / (2 * Real.sqrt (a / 2))) = |t| := by
      have hne : Real.sqrt (a / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    nlinarith
  calc
    |t| ^ k * Real.exp (-a * t ^ 2)
        ≤ ((k.factorial : ℝ) * Real.exp |t|) * Real.exp (-a * t ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp (|t| - a * t ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (k.factorial : ℝ) * Real.exp (1 / (2 * a) - (a / 2) * t ^ 2) := by
          gcongr
    _ = (k.factorial : ℝ) * Real.exp (1 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma d_integrable_pow_mul_exp (k : ℕ) (a x0 : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - x0) ^ 2)) volume := by
  have hg : Integrable (fun t : ℝ => Real.exp (-(a / 4) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hcont : Continuous (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - x0) ^ 2)) := by fun_prop
  have hdom : Integrable (fun t : ℝ =>
      (Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a))) *
        Real.exp (-(a / 4) * t ^ 2)) volume := hg.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
  have hexp_sh : Real.exp (-a * (t - x0) ^ 2) ≤ Real.exp (a * x0 ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (t - 2 * x0)]
  have hb := d_pow_mul_exp_le k (a / 2) (by positivity) t
  have hhalf : 1 / (2 * (a / 2)) = 1 / a := by field_simp
  have hq : -(a / 2 / 2) = -(a / 4) := by ring
  rw [hhalf, hq] at hb
  calc
    |t| ^ k * Real.exp (-a * (t - x0) ^ 2)
        ≤ |t| ^ k * (Real.exp (a * x0 ^ 2) * Real.exp (-(a / 2) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_sh (pow_nonneg (abs_nonneg _) _)
    _ = Real.exp (a * x0 ^ 2) * (|t| ^ k * Real.exp (-(a / 2) * t ^ 2)) := by ring
    _ ≤ Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a) * Real.exp (-(a / 4) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := by ring

private lemma d_tendsto_pow_mul_exp_zero (k : ℕ) (a x0 : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - x0) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => |t| ^ k * Real.exp (-a * (t - x0) ^ 2)) atBot (𝓝 0) := by
  have hbound : ∀ t : ℝ,
      |t| ^ k * Real.exp (-a * (t - x0) ^ 2) ≤
        (Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a))) *
          Real.exp (-(a / 4) * t ^ 2) := by
    intro t
    have hexp_sh : Real.exp (-a * (t - x0) ^ 2) ≤ Real.exp (a * x0 ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (t - 2 * x0)]
    have hb := d_pow_mul_exp_le k (a / 2) (by positivity) t
    have hhalf : 1 / (2 * (a / 2)) = 1 / a := by field_simp
    have hq : -(a / 2 / 2) = -(a / 4) := by ring
    rw [hhalf, hq] at hb
    calc
      |t| ^ k * Real.exp (-a * (t - x0) ^ 2)
          ≤ Real.exp (a * x0 ^ 2) * (|t| ^ k * Real.exp (-(a / 2) * t ^ 2)) := by
            nlinarith [pow_nonneg (abs_nonneg t) k, hexp_sh]
      _ ≤ Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a) * Real.exp (-(a / 4) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = _ := by ring
  have htop_exp : Tendsto (fun t : ℝ => Real.exp (-(a / 4) * t ^ 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have hmul : Tendsto (fun t : ℝ => (a / 4) * t ^ 2) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by positivity)).mpr hsq
    simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hmul
  have hbot_exp : Tendsto (fun t : ℝ => Real.exp (-(a / 4) * t ^ 2)) atBot (𝓝 0) := by
    have heven : (fun t : ℝ => Real.exp (-(a / 4) * t ^ 2)) =
        (fun t : ℝ => Real.exp (-(a / 4) * (-t) ^ 2)) := by ext t; simp
    rw [heven]
    exact htop_exp.comp tendsto_neg_atBot_atTop
  constructor
  · exact squeeze_zero (fun t => mul_nonneg (pow_nonneg (abs_nonneg t) k) (Real.exp_pos _).le) hbound
      (by simpa using htop_exp.const_mul (Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a))))
  · exact squeeze_zero (fun t => mul_nonneg (pow_nonneg (abs_nonneg t) k) (Real.exp_pos _).le) hbound
      (by simpa using hbot_exp.const_mul (Real.exp (a * x0 ^ 2) * ((k.factorial : ℝ) * Real.exp (1 / a))))

private noncomputable def d_hermite : ℕ → ℝ → ℂ
  | 0, _ => 1
  | 1, t => (t : ℂ)
  | n + 2, t => (t : ℂ) * d_hermite (n + 1) t - (((n + 1 : ℕ) : ℂ) / 2) * d_hermite n t

private lemma d_hermite_isPolyGauss (n : ℕ) :
    d_IsPolyGauss (fun t : ℝ => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      refine ⟨1, fun _ => 1, fun t => ?_⟩
      simp [d_hermite]
    | 1 =>
      refine ⟨2, fun k => if k = 1 then 1 else 0, fun t => ?_⟩
      simp [d_hermite]
    | m + 2 =>
      rcases ih (m + 1) (by omega) with ⟨N1, c1, hc1⟩
      rcases ih m (by omega) with ⟨N2, c2, hc2⟩
      have hmul_t : d_IsPolyGauss (fun t : ℝ => ((t : ℂ) * d_hermite (m + 1) t) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) := by
        refine ⟨N1 + 1, fun k => if k = 0 then 0 else c1 (k - 1), fun t => ?_⟩
        have h1 := hc1 t
        have hsum : (∑ k ∈ Finset.range (N1 + 1), (if k = 0 then 0 else c1 (k - 1)) * (t : ℂ) ^ k) =
            (t : ℂ) * ∑ k ∈ Finset.range N1, c1 k * (t : ℂ) ^ k := by
          rw [Finset.sum_range_succ', Finset.mul_sum]
          simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
        rw [hsum, mul_assoc, ← h1]
        ring
      have hsub : d_IsPolyGauss (fun t : ℝ =>
          (-(((m + 1 : ℕ) : ℂ) / 2)) * (d_hermite m t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))) :=
        d_IsPolyGauss_const_mul _ ⟨N2, c2, hc2⟩
      have heq : (fun t : ℝ => d_hermite (m + 2) t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) =
          fun t : ℝ => ((t : ℂ) * d_hermite (m + 1) t) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) +
            (-(((m + 1 : ℕ) : ℂ) / 2)) * (d_hermite m t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) := by
        ext t; simp [d_hermite]; ring
      rw [heq]
      exact d_IsPolyGauss_add hmul_t hsub

private lemma d_polyGauss_memLp {φ : Wavefunction} (hφ : d_IsPolyGauss φ) :
    MemLp φ 2 volume := by
  rcases hφ with ⟨N, c, hc⟩
  have hcont : Continuous φ := by
    have heq : φ = fun t : ℝ => (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) :=
      funext hc
    rw [heq]
    refine (continuous_finsetSum _ fun k _ => ?_).mul ?_
    · exact continuous_const.mul (Complex.continuous_ofReal.pow k)
    · fun_prop
  have hsq : Integrable (fun t : ℝ => ‖φ t‖ ^ 2) volume := by
    have hsum_int : Integrable (fun t : ℝ =>
        (N : ℝ) * ∑ k ∈ Finset.range N, (‖c k‖ ^ 2) * (|t| ^ (2 * k) * Real.exp (-(t ^ 2)))) volume := by
      refine (integrable_finsetSum (Finset.range N) fun k _ => ?_).const_mul (N : ℝ)
      have hi : Integrable (fun t : ℝ => |t| ^ (2 * k) * Real.exp (-(t ^ 2))) volume := by
        simpa using d_integrable_pow_mul_exp (2 * k) 1 0 zero_lt_one
      exact hi.const_mul (‖c k‖ ^ 2)
    refine hsum_int.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hc t, norm_mul, Complex.norm_exp, Complex.ofReal_re, mul_pow]
    have hexp2 : (Real.exp (-((t ^ 2) / 2))) ^ 2 = Real.exp (-(t ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp2]
    have hcs : ‖∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k‖ ^ 2 ≤
        (N : ℝ) * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * |t| ^ (2 * k) := by
      have h1 : ‖∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k‖ ≤
          ∑ k ∈ Finset.range N, ‖c k * (t : ℂ) ^ k‖ := norm_sum_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ)) (fun k => ‖c k * (t : ℂ) ^ k‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h3
      refine h2.trans (h3.trans_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm k 2]
    calc
      ‖∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k‖ ^ 2 * Real.exp (-(t ^ 2))
          ≤ ((N : ℝ) * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * |t| ^ (2 * k)) * Real.exp (-(t ^ 2)) :=
            mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le
      _ = (N : ℝ) * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * (|t| ^ (2 * k) * Real.exp (-(t ^ 2))) := by
            rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 hsq

private lemma d_hermite_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (d_hermite n) (if n = 0 then 0 else (n : ℂ) * d_hermite (n - 1) t) t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simpa [d_hermite] using hasDerivAt_const t (1 : ℂ)
    | 1 =>
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [d_hermite] using hof
    | m + 2 =>
      have hd1 := ih (m + 1) (by omega)
      have hd0 := ih m (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hd1 ⊢
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hterm1 : HasDerivAt (fun s : ℝ => (s : ℂ) * d_hermite (m + 1) s)
          (1 * d_hermite (m + 1) t + (t : ℂ) * (((m + 1 : ℕ) : ℂ) * d_hermite m t)) t :=
        hof.mul hd1
      have hterm2 : HasDerivAt (fun s : ℝ => (((m + 1 : ℕ) : ℂ) / 2) * d_hermite m s)
          ((((m + 1 : ℕ) : ℂ) / 2) * (if m = 0 then 0 else (m : ℂ) * d_hermite (m - 1) t)) t :=
        hd0.const_mul _
      have hsub : HasDerivAt (fun s : ℝ => (s : ℂ) * d_hermite (m + 1) s - (((m + 1 : ℕ) : ℂ) / 2) * d_hermite m s)
          (1 * d_hermite (m + 1) t + (t : ℂ) * (((m + 1 : ℕ) : ℂ) * d_hermite m t) -
            (((m + 1 : ℕ) : ℂ) / 2) * (if m = 0 then 0 else (m : ℂ) * d_hermite (m - 1) t)) t :=
        hterm1.sub hterm2
      have hderiv_eq :
          1 * d_hermite (m + 1) t + (t : ℂ) * (((m + 1 : ℕ) : ℂ) * d_hermite m t) -
            (((m + 1 : ℕ) : ℂ) / 2) * (if m = 0 then 0 else (m : ℂ) * d_hermite (m - 1) t) =
          ((m + 2 : ℕ) : ℂ) * d_hermite (m + 1) t := by
        cases m with
        | zero => simp [d_hermite]; ring
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hrec : d_hermite (k + 2) t = (t : ℂ) * d_hermite (k + 1) t - (((k + 1 : ℕ) : ℂ) / 2) * d_hermite k t := rfl
          rw [hrec]; push_cast; ring
      rw [hderiv_eq] at hsub
      exact hsub

private lemma d_B_hermite_gauss (n : ℕ) (xp : PhaseSpace) :
    d_B (fun t : ℝ => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp =
      ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ)) *
        (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) ^ n := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let F : ℝ → ℂ := fun t => Complex.exp (-(((t - xp.1 / 2) : ℂ) ^ 2) - Complex.I * (xp.2 : ℂ) * ((t - xp.1 / 2) : ℂ))
  have hF_norm : ∀ t : ℝ, ‖F t‖ = Real.exp (-((t - xp.1 / 2) ^ 2)) := by
    intro t
    dsimp only [F]
    rw [Complex.norm_exp]
    congr 1
    have hre : (-(((t - xp.1 / 2) : ℂ) ^ 2) - Complex.I * (xp.2 : ℂ) * ((t - xp.1 / 2) : ℂ)).re =
        -((t - xp.1 / 2) ^ 2) := by
      have hcast : -(((t - xp.1 / 2) : ℂ) ^ 2) = ((-((t - xp.1 / 2) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      have hcast2 : Complex.I * (xp.2 : ℂ) * ((t - xp.1 / 2) : ℂ) =
          Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, hcast2, Complex.sub_re, Complex.ofReal_re, Complex.mul_re]
      simp
    exact hre
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F ((-2 * (t : ℂ) + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ))) * F t) t := by
    intro t
    have harg : HasDerivAt (fun s : ℝ => -(((s - xp.1 / 2) : ℂ) ^ 2) - Complex.I * (xp.2 : ℂ) * ((s - xp.1 / 2) : ℂ))
        (-2 * (t : ℂ) + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ))) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ) - (xp.1 / 2 : ℂ))) 1 t := by
        simpa using Complex.ofRealCLM.hasDerivAt.sub_const ((xp.1 / 2 : ℝ) : ℂ)
      have h2 : HasDerivAt (fun s : ℝ => -(((s : ℂ) - (xp.1 / 2 : ℂ)) ^ 2))
          (-(2 * ((t : ℂ) - (xp.1 / 2 : ℂ)) ^ 1 * 1)) t := (h1.pow 2).neg
      have h3 : HasDerivAt (fun s : ℝ => Complex.I * (xp.2 : ℂ) * ((s : ℂ) - (xp.1 / 2 : ℂ)))
          (Complex.I * (xp.2 : ℂ) * 1) t := h1.const_mul _
      have hsub : HasDerivAt (fun s : ℝ => -(((s : ℂ) - (xp.1 / 2 : ℂ)) ^ 2) - Complex.I * (xp.2 : ℂ) * ((s : ℂ) - (xp.1 / 2 : ℂ)))
          (-(2 * ((t : ℂ) - (xp.1 / 2 : ℂ)) ^ 1 * 1) - Complex.I * (xp.2 : ℂ) * 1) t := h2.sub h3
      have hval : -(2 * ((t : ℂ) - (xp.1 / 2 : ℂ)) ^ 1 * 1) - Complex.I * (xp.2 : ℂ) * 1 =
          -2 * (t : ℂ) + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) := by ring
      rw [hval] at hsub
      exact hsub
    simpa [F, mul_comm] using harg.cexp
  have hI_eq : ∀ m : ℕ,
      (∫ t : ℝ, F t * d_hermite m t) =
        (Real.sqrt Real.pi : ℂ) * Complex.exp ((-((xp.2 ^ 2) / 4 : ℝ) : ℂ)) *
          (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [d_hermite, mul_one, pow_zero]
      have hpt : (fun t : ℝ => F t) =
          fun t : ℝ => Complex.exp (Complex.I * ((-xp.2 : ℝ) : ℂ) * ((t - xp.1 / 2 : ℝ) : ℂ)) *
            Complex.exp (-((1 : ℝ) : ℂ) * ((t - xp.1 / 2 : ℝ) : ℂ) ^ 2) := by
        ext t; dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hpt,
        integral_sub_right_eq_self
          (fun s : ℝ => Complex.exp (Complex.I * ((-xp.2 : ℝ) : ℂ) * (s : ℂ)) *
            Complex.exp (-((1 : ℝ) : ℂ) * (s : ℂ) ^ 2)) (xp.1 / 2),
        fourierIntegral_gaussian (by norm_num : (0 : ℝ) < ((1 : ℝ) : ℂ).re)]
      have hsqrt_pi : ((Real.pi : ℂ) / ((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
        have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        rw [hcast, Complex.ofReal_one, div_one, ← Complex.ofReal_cpow hpi.le, Real.sqrt_eq_rpow]
      rw [hsqrt_pi]
      congr 2; push_cast; ring
    | succ k ih =>
      -- Total derivative of F(t) * d_hermite k t is ((x - i p) * h_k(t) - 2 * h_{k+1}(t)) * F(t)
      have hderiv : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ => F s * d_hermite k s)
            ((((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * (F t * d_hermite k t)) -
              2 * (F t * d_hermite (k + 1) t)) t := by
        intro t
        have hprod := (hF_deriv t).mul (d_hermite_hasDerivAt k t)
        have halg :
            (-2 * (t : ℂ) + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ))) * F t * d_hermite k t +
              F t * (if k = 0 then 0 else (k : ℂ) * d_hermite (k - 1) t) =
            ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * (F t * d_hermite k t) -
              2 * (F t * d_hermite (k + 1) t) := by
          cases k with
          | zero => simp [d_hermite]; ring
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hrec : d_hermite (j + 2) t = (t : ℂ) * d_hermite (j + 1) t - (((j + 1 : ℕ) : ℂ) / 2) * d_hermite j t := rfl
            rw [hrec]; ring
        rwa [halg] at hprod
      -- Integrability and limits at ±∞ of F(t) * d_hermite m t
      have hFh_int : ∀ m : ℕ, Integrable (fun t : ℝ => F t * d_hermite m t) volume := by
        intro m
        rcases d_hermite_isPolyGauss m with ⟨N, c, hc⟩
        have hpoly : ∀ t : ℝ, d_hermite m t = ∑ j ∈ Finset.range N, c j * (t : ℂ) ^ j := by
          intro t
          have h1 := hc t
          exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1
        have hcont : Continuous (fun t : ℝ => F t * d_hermite m t) := by
          simp_rw [hpoly]
          have hFc : Continuous F := by dsimp only [F]; fun_prop
          exact hFc.mul (continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.pow j))
        have hdom : Integrable (fun t : ℝ => ∑ j ∈ Finset.range N, ‖c j‖ * (|t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2)))) volume := by
          refine integrable_finsetSum _ fun j _ => ?_
          have hj : Integrable (fun t : ℝ => |t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2))) volume := by
            simpa using d_integrable_pow_mul_exp j 1 (xp.1 / 2) zero_lt_one
          exact hj.const_mul _
        refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [norm_mul, hF_norm t, hpoly t]
        calc
          Real.exp (-((t - xp.1 / 2) ^ 2)) * ‖∑ j ∈ Finset.range N, c j * (t : ℂ) ^ j‖
              ≤ Real.exp (-((t - xp.1 / 2) ^ 2)) * ∑ j ∈ Finset.range N, ‖c j * (t : ℂ) ^ j‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
          _ = ∑ j ∈ Finset.range N, ‖c j‖ * (|t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2))) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
      have hFh_tendsto : Tendsto (fun t : ℝ => F t * d_hermite k t) atBot (𝓝 0) ∧
          Tendsto (fun t : ℝ => F t * d_hermite k t) atTop (𝓝 0) := by
        rcases d_hermite_isPolyGauss k with ⟨N, c, hc⟩
        have hpoly : ∀ t : ℝ, d_hermite k t = ∑ j ∈ Finset.range N, c j * (t : ℂ) ^ j :=
          fun t => mul_right_cancel₀ (Complex.exp_ne_zero _) (hc t)
        have hle : ∀ t : ℝ,
            ‖F t * d_hermite k t‖ ≤ ∑ j ∈ Finset.range N, ‖c j‖ * (|t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2))) := by
          intro t
          rw [norm_mul, hF_norm t, hpoly t]
          calc
            Real.exp (-((t - xp.1 / 2) ^ 2)) * ‖∑ j ∈ Finset.range N, c j * (t : ℂ) ^ j‖
                ≤ Real.exp (-((t - xp.1 / 2) ^ 2)) * ∑ j ∈ Finset.range N, ‖c j * (t : ℂ) ^ j‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
            _ = ∑ j ∈ Finset.range N, ‖c j‖ * (|t| ^ j * Real.exp (-((t - xp.1 / 2) ^ 2))) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
        constructor
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
          have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range N, (0 : ℝ) := by simp
          rw [h0]
          exact tendsto_finsetSum _ fun j _ => by
            have ht := (d_tendsto_pow_mul_exp_zero j 1 (xp.1 / 2) zero_lt_one).2
            simpa using ht.const_mul ‖c j‖
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
          have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range N, (0 : ℝ) := by simp
          rw [h0]
          exact tendsto_finsetSum _ fun j _ => by
            have ht := (d_tendsto_pow_mul_exp_zero j 1 (xp.1 / 2) zero_lt_one).1
            simpa using ht.const_mul ‖c j‖
      have hzero := integral_of_hasDerivAt_of_tendsto hderiv
        (((hFh_int k).const_mul _).sub ((hFh_int (k + 1)).const_mul 2)) hFh_tendsto.1 hFh_tendsto.2
      rw [sub_self, integral_sub ((hFh_int k).const_mul _) ((hFh_int (k + 1)).const_mul 2),
        integral_const_mul, integral_const_mul, sub_eq_zero] at hzero
      have hstep : (∫ t : ℝ, F t * d_hermite (k + 1) t) =
          (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) * (∫ t : ℝ, F t * d_hermite k t) := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        rw [div_mul_eq_mul_div, eq_div_iff h2]
        linear_combination -hzero
      rw [hstep, ih, pow_succ]
      ring
  -- Connect d_B to ∫ F * d_hermite n
  unfold d_B
  have hpt : ∀ t : ℝ,
      conj (coherent xp t) * (d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) =
        (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ))) *
          (F t * d_hermite n t) := by
    intro t
    unfold coherent
    dsimp only [F]
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hexp :
        Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) =
        Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ)) *
          Complex.exp (-(((t - xp.1 / 2) : ℂ) ^ 2) - Complex.I * (xp.2 : ℂ) * ((t - xp.1 / 2) : ℂ)) := by
      simp only [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
          (d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))
          = ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
              Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) * d_hermite n t := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpt]
  rw [integral_const_mul, hI_eq n]
  have hrp_sq :
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) =
        ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, d_rpow_neg_quarter_mul_sqrt]
  have hexp_comb :
      Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ)) * Complex.exp ((-((xp.2 ^ 2) / 4 : ℝ) : ℂ)) =
        Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ)) *
        ((Real.sqrt Real.pi : ℂ) * Complex.exp ((-((xp.2 ^ 2) / 4 : ℝ) : ℂ)) *
          (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) ^ n)
        = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          (Complex.exp ((-((xp.1 ^ 2) / 4 : ℝ) : ℂ)) * Complex.exp ((-((xp.2 ^ 2) / 4 : ℝ) : ℂ))) *
          (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2) ^ n := by ring
    _ = _ := by rw [hrp_sq, hexp_comb]

private lemma d_B_hermite_gauss_integrable (n : ℕ) :
    Integrable (d_B (fun t : ℝ => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))) volume := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : Continuous (d_B (fun t : ℝ => d_hermite n t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))) :=
    d_B_continuous (d_polyGauss_memLp (d_hermite_isPolyGauss n))
  have hdom : Integrable (fun xp : PhaseSpace =>
      (Real.rpow Real.pi ((1 : ℝ) / 4) * (n.factorial : ℝ) * Real.exp 2) *
        Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
    have h0 : Integrable (fun xp : PhaseSpace => Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
      simpa using d_integrable_exp_2d (1 / 8) 0 0 (by norm_num)
    exact h0.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun xp => ?_)
  have hrp_pos : 0 < Real.rpow Real.pi ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hpi _
  rw [d_B_hermite_gauss n xp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hrp_pos, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, norm_pow]
  set r : ℝ := ‖((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) / 2‖
  have hr2 : r ^ 2 = (xp.1 ^ 2 + xp.2 ^ 2) / 4 := by
    dsimp only [r]
    rw [norm_div, div_pow, Complex.norm_ofNat, ← Complex.normSq_eq_norm_sq]
    have hns : Complex.normSq ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) = xp.1 ^ 2 + xp.2 ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hns]; ring
  have h1 : r ^ n / (n.factorial : ℝ) ≤ Real.exp r := Real.pow_div_factorial_le_exp r (norm_nonneg _) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h2 : r ^ n ≤ (n.factorial : ℝ) * Real.exp r := by
    rw [mul_comm]; exact (div_le_iff₀ hfac).mp h1
  have h3 : r - r ^ 2 ≤ 2 - (1 / 2) * r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have hexp_le : r ^ n * Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2) / 4)) ≤
      (n.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) := by
    have hr_neg : -((xp.1 ^ 2 + xp.2 ^ 2) / 4) = -(r ^ 2) := by linarith
    have hr_neg8 : -(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2) = -(1 / 2) * r ^ 2 := by linarith
    rw [hr_neg, hr_neg8]
    calc
      r ^ n * Real.exp (-(r ^ 2))
          ≤ ((n.factorial : ℝ) * Real.exp r) * Real.exp (-(r ^ 2)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (n.factorial : ℝ) * Real.exp (r - r ^ 2) := by
            rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ (n.factorial : ℝ) * Real.exp (2 - (1 / 2) * r ^ 2) := by gcongr
      _ = (n.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 2) * r ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrp_nn : 0 ≤ Real.rpow Real.pi ((1 : ℝ) / 4) := Real.rpow_nonneg hpi.le _
  have hmul := mul_le_mul_of_nonneg_left hexp_le hrp_nn
  linarith

end WH_H2_Hermite

section WH_H3_QuantitativeApprox

/-! ### Quantitative Hermite-Gaussian approximation from an exponential Husimi moment -/

private lemma h3_hermite_deg (k : ℕ) :
    ∃ c : ℕ → ℂ, ∀ t : ℝ, d_hermite k t = ∑ j ∈ Finset.range (k + 1), c j * (t : ℂ) ^ j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      refine ⟨fun _ => 1, fun t => ?_⟩
      simp [d_hermite]
    | 1 =>
      refine ⟨fun j => if j = 1 then 1 else 0, fun t => ?_⟩
      simp [d_hermite, Finset.sum_range_succ]
    | m + 2 =>
      rcases ih (m + 1) (by omega) with ⟨c1, hc1⟩
      rcases ih m (by omega) with ⟨c2, hc2⟩
      refine ⟨fun j => (if j = 0 then 0 else c1 (j - 1)) -
        (if j < m + 1 then (((m + 1 : ℕ) : ℂ) / 2) * c2 j else 0), fun t => ?_⟩
      have hsub :
          (∑ j ∈ Finset.range (m + 3),
            ((if j = 0 then 0 else c1 (j - 1)) -
              (if j < m + 1 then (((m + 1 : ℕ) : ℂ) / 2) * c2 j else 0)) * (t : ℂ) ^ j) =
          (∑ j ∈ Finset.range (m + 3), (if j = 0 then 0 else c1 (j - 1)) * (t : ℂ) ^ j) -
          (∑ j ∈ Finset.range (m + 3),
            (if j < m + 1 then (((m + 1 : ℕ) : ℂ) / 2) * c2 j else 0) * (t : ℂ) ^ j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hterm1 :
          (∑ j ∈ Finset.range (m + 3), (if j = 0 then 0 else c1 (j - 1)) * (t : ℂ) ^ j) =
          (t : ℂ) * d_hermite (m + 1) t := by
        rw [Finset.sum_range_succ', hc1 t, Finset.mul_sum]
        simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
      have hterm2 :
          (∑ j ∈ Finset.range (m + 3),
            (if j < m + 1 then (((m + 1 : ℕ) : ℂ) / 2) * c2 j else 0) * (t : ℂ) ^ j) =
          (((m + 1 : ℕ) : ℂ) / 2) * d_hermite m t := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hc2 t, Finset.mul_sum]
        simp only [show ¬(m + 2 < m + 1) by omega, show ¬(m + 1 < m + 1) by omega,
          ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        simp only [hjm, ↓reduceIte]
        ring
      rw [hsub, hterm1, hterm2]
      rfl

private lemma h3_hermite_lincomb_poly (n : ℕ) (α : ℕ → ℂ) :
    ∃ a : ℕ → ℂ, ∀ t : ℝ,
      (∑ k ∈ Finset.range (n + 1), α k * (d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))) =
        (∑ j ∈ Finset.range (n + 1), a j * (t : ℂ) ^ j) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) := by
  choose c hc using h3_hermite_deg
  refine ⟨fun j => ∑ k ∈ Finset.range (n + 1), if j < k + 1 then α k * c k j else 0, fun t => ?_⟩
  have h1 :
      (∑ k ∈ Finset.range (n + 1), α k * (d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))) =
      (∑ k ∈ Finset.range (n + 1), α k * d_hermite k t) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  congr 1
  have h2 :
      (∑ k ∈ Finset.range (n + 1), α k * d_hermite k t) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1), (if j < k + 1 then α k * c k j else 0) * (t : ℂ) ^ j := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [hc k t, Finset.mul_sum]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) := Finset.range_mono hkn
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      simp only [hjk, ↓reduceIte]
      ring
    · intro j _ hjn
      have hnot : ¬(j < k + 1) := by simpa [Finset.mem_range] using hjn
      simp [hnot]
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

private lemma h3_norm_exp_tail_le (z : ℂ) (N : ℕ) :
    ‖Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ)‖ ≤
      (2 : ℝ)⁻¹ ^ N * Real.exp (2 * ‖z‖) := by
  have h1 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z N
  have hsum1 : HasSum (fun k : ℕ => ‖z‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖z‖
  have hsum2 : HasSum (fun k : ℕ => (2 * ‖z‖) ^ k / (k.factorial : ℝ)) (Real.exp (2 * ‖z‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * ‖z‖)
  have htail1 : HasSum (fun m : ℕ => ‖z‖ ^ (m + N) / ((m + N).factorial : ℝ))
      (Real.exp ‖z‖ - ∑ k ∈ Finset.range N, ‖z‖ ^ k / (k.factorial : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr hsum1
  have htail2 : HasSum (fun m : ℕ => (2 * ‖z‖) ^ (m + N) / ((m + N).factorial : ℝ))
      (Real.exp (2 * ‖z‖) - ∑ k ∈ Finset.range N, (2 * ‖z‖) ^ k / (k.factorial : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr hsum2
  have htail1_mul : HasSum (fun m : ℕ => (2 : ℝ) ^ N * (‖z‖ ^ (m + N) / ((m + N).factorial : ℝ)))
      ((2 : ℝ) ^ N * (Real.exp ‖z‖ - ∑ k ∈ Finset.range N, ‖z‖ ^ k / (k.factorial : ℝ))) :=
    htail1.mul_left ((2 : ℝ) ^ N)
  have hle_tail :
      (2 : ℝ) ^ N * (Real.exp ‖z‖ - ∑ k ∈ Finset.range N, ‖z‖ ^ k / (k.factorial : ℝ)) ≤
      Real.exp (2 * ‖z‖) - ∑ k ∈ Finset.range N, (2 * ‖z‖) ^ k / (k.factorial : ℝ) := by
    refine hasSum_le (fun m => ?_) htail1_mul htail2
    rw [mul_div_assoc', mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left N m)
  have hsum2_nn : 0 ≤ ∑ k ∈ Finset.range N, (2 * ‖z‖) ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hbound : (2 : ℝ) ^ N * (Real.exp ‖z‖ - ∑ k ∈ Finset.range N, ‖z‖ ^ k / (k.factorial : ℝ)) ≤
      Real.exp (2 * ‖z‖) := by linarith
  have hdiv : Real.exp ‖z‖ - ∑ k ∈ Finset.range N, ‖z‖ ^ k / (k.factorial : ℝ) ≤
      (2 : ℝ)⁻¹ ^ N * Real.exp (2 * ‖z‖) := by
    rw [inv_pow, inv_mul_eq_div]
    exact (le_div_iff₀' h2pow_pos).mpr hbound
  exact h1.trans hdiv

private lemma h3_inv_two_le_exp_neg_half : (2 : ℝ)⁻¹ ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hhalf

private noncomputable def h3_cohPoly (n : ℕ) (yq : PhaseSpace) : Wavefunction :=
  fun t =>
    ((Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((yq.1 ^ 2 + yq.2 ^ 2) / 4)) : ℝ) : ℂ) *
      ∑ k ∈ Finset.range (n + 1),
        ((((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) ^ k) / (k.factorial : ℂ)) *
          (d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))

private lemma h3_cohPoly_B_eq (n : ℕ) (yq xp : PhaseSpace) :
    d_B (h3_cohPoly n yq) xp =
      Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
        ∑ k ∈ Finset.range (n + 1),
          ((((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * ((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) / 2) ^ k /
            (k.factorial : ℂ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold h3_cohPoly
  rw [d_B_const_mul,
    d_B_sum (Finset.range (n + 1)) _ (fun k _ => (d_polyGauss_memLp (d_hermite_isPolyGauss k)).const_mul _)]
  simp_rw [d_B_const_mul, d_B_hermite_gauss]
  have hfactor :
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((yq.1 ^ 2 + yq.2 ^ 2) / 4)) : ℝ) : ℂ) *
        (((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ))) =
      Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    have hrp1 : ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, d_rpow_neg_quarter_mul_quarter, Complex.ofReal_one]
    have hexp1 :
        Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
          Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ)) =
        Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    have hneg_cast : (Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4) : ℝ) : ℂ)) =
        Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hneg_cast]
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
          (((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ)))
          = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ)) *
            (Complex.exp ((-((yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
              Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2) / 4 : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hrp1, one_mul, hexp1]
  rw [← hfactor, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow, div_pow, mul_pow]
  ring

private lemma h3_coh_factor (yq xp : PhaseSpace) :
    d_B (coherent yq) xp =
      Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
        Complex.exp (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * ((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) / 2) := by
  rw [d_coherent_inner, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma h3_coh_tail_pointwise (n : ℕ) (yq xp : PhaseSpace)
    (hyq : yq.1 ^ 2 + yq.2 ^ 2 ≤ (n : ℝ) / 8) :
    ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖ ≤
      Real.exp (-(n : ℝ) / 4) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) := by
  rw [h3_coh_factor yq xp, h3_cohPoly_B_eq n yq xp, ← mul_sub, norm_mul, Complex.norm_exp,
    Complex.neg_re, Complex.ofReal_re]
  set z : ℂ := ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * ((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) / 2
  have htail := h3_norm_exp_tail_le z (n + 1)
  have h2z_le : 2 * ‖z‖ ≤ (xp.1 ^ 2 + xp.2 ^ 2) / 8 + 2 * (yq.1 ^ 2 + yq.2 ^ 2) := by
    have hz2 : (2 * ‖z‖) ^ 2 = (xp.1 ^ 2 + xp.2 ^ 2) * (yq.1 ^ 2 + yq.2 ^ 2) := by
      dsimp only [z]
      rw [mul_pow, norm_div, norm_mul, div_pow, mul_pow, Complex.norm_ofNat,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      have h1 : Complex.normSq ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) = xp.1 ^ 2 + xp.2 ^ 2 := by
        simp [Complex.normSq_apply]; ring
      have h2 : Complex.normSq ((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) = yq.1 ^ 2 + yq.2 ^ 2 := by
        simp [Complex.normSq_apply]; ring
      rw [h1, h2]; ring
    have hrhs_nn : 0 ≤ (xp.1 ^ 2 + xp.2 ^ 2) / 8 + 2 * (yq.1 ^ 2 + yq.2 ^ 2) := by positivity
    have hsq_le : (2 * ‖z‖) ^ 2 ≤ ((xp.1 ^ 2 + xp.2 ^ 2) / 8 + 2 * (yq.1 ^ 2 + yq.2 ^ 2)) ^ 2 := by
      rw [hz2]
      nlinarith [sq_nonneg ((xp.1 ^ 2 + xp.2 ^ 2) / 8 - 2 * (yq.1 ^ 2 + yq.2 ^ 2))]
    nlinarith [norm_nonneg z]
  have hpow_le : (2 : ℝ)⁻¹ ^ (n + 1) ≤ Real.exp (-(n : ℝ) / 2) := by
    have hstep1 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n]
    have hstep2 : (2 : ℝ)⁻¹ ^ n ≤ Real.exp (-(1 / 2 : ℝ)) ^ n :=
      pow_le_pow_left₀ (by norm_num) h3_inv_two_le_exp_neg_half n
    rw [← Real.exp_nat_mul] at hstep2
    have harg : (n : ℝ) * -(1 / 2 : ℝ) = -(n : ℝ) / 2 := by ring
    rw [harg] at hstep2
    exact hstep1.trans hstep2
  calc
    Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4)) *
        ‖Complex.exp z - ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ)‖
        ≤ Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4)) *
          ((2 : ℝ)⁻¹ ^ (n + 1) * Real.exp (2 * ‖z‖)) :=
          mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    _ = (2 : ℝ)⁻¹ ^ (n + 1) *
          Real.exp (-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4) + 2 * ‖z‖) := by
          rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    _ ≤ Real.exp (-(n : ℝ) / 2) *
          Real.exp ((n : ℝ) / 4 + -(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) := by
          apply mul_le_mul hpow_le _ (Real.exp_pos _).le (Real.exp_pos _).le
          apply Real.exp_le_exp.mpr
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith [h2z_le, hyq, hn_nn]
    _ = Real.exp (-(n : ℝ) / 4) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) := by
          rw [Real.exp_add, ← mul_assoc, ← Real.exp_add]
          congr 2; ring

private lemma h3_coh_tail_lintegral (n : ℕ) (yq : PhaseSpace)
    (hyq : yq.1 ^ 2 + yq.2 ^ 2 ≤ (n : ℝ) / 8) :
    (∫⁻ xp : PhaseSpace, ENNReal.ofReal ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖) ≤
      ENNReal.ofReal (8 * Real.pi * Real.exp (-(n : ℝ) / 4)) := by
  have hint : Integrable (fun xp : PhaseSpace =>
      Real.exp (-(n : ℝ) / 4) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
    have h0 : Integrable (fun xp : PhaseSpace => Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) volume := by
      simpa using d_integrable_exp_2d (1 / 8) 0 0 (by norm_num)
    exact h0.const_mul _
  have hval : (∫ xp : PhaseSpace,
      Real.exp (-(n : ℝ) / 4) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) =
      8 * Real.pi * Real.exp (-(n : ℝ) / 4) := by
    rw [integral_const_mul]
    have h0 : (∫ xp : PhaseSpace, Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) = 8 * Real.pi := by
      have h2 := d_integral_exp_2d (1 / 8) 0 0 (by norm_num)
      simp only [sub_zero] at h2
      rw [h2]; ring
    rw [h0]; ring
  calc
    (∫⁻ xp : PhaseSpace, ENNReal.ofReal ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖)
        ≤ ∫⁻ xp : PhaseSpace,
            ENNReal.ofReal (Real.exp (-(n : ℝ) / 4) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) :=
          lintegral_mono fun xp => ENNReal.ofReal_le_ofReal (h3_coh_tail_pointwise n yq xp hyq)
    _ = ENNReal.ofReal (∫ xp : PhaseSpace,
          Real.exp (-(n : ℝ) / 4) * Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2))) :=
          (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)).symm
    _ = ENNReal.ofReal (8 * Real.pi * Real.exp (-(n : ℝ) / 4)) := by rw [hval]

private lemma h3_norm_B_le_one {f : Wavefunction} (hf : IsWavefunction f) (xp : PhaseSpace) :
    ‖d_B f xp‖ ≤ 1 := by
  have hc_sq : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (d_coherent_memLp xp).aestronglyMeasurable).1 (d_coherent_memLp xp)
  have hf_sq : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.1.aestronglyMeasurable).1 hf.1
  have hc_norm : (∫ t : ℝ, ‖coherent xp t‖ ^ 2) = 1 := by
    have hpt : (fun t : ℝ => ‖coherent xp t‖ ^ 2) =
        fun t : ℝ => (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
      ext t
      rw [← Complex.normSq_eq_norm_sq, d_coherent_normSq]
    rw [hpt, integral_const_mul,
      integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(s ^ 2))) xp.1]
    have hg1 : (∫ s : ℝ, Real.exp (-(s ^ 2))) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hg1, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  have hf_norm : (∫ t : ℝ, ‖f t‖ ^ 2) = 1 := by
    simpa [Complex.normSq_eq_norm_sq] using hf.2
  have hprod_int : Integrable (fun t : ℝ => ‖coherent xp t‖ * ‖f t‖) volume := by
    have h1 := (d_integrable_conj_coherent_mul hf.1 xp).norm
    simpa [norm_mul, Complex.norm_conj] using h1
  calc
    ‖d_B f xp‖ = ‖∫ t : ℝ, conj (coherent xp t) * f t‖ := rfl
    _ ≤ ∫ t : ℝ, ‖conj (coherent xp t) * f t‖ := norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖coherent xp t‖ * ‖f t‖ := by simp_rw [norm_mul, Complex.norm_conj]
    _ ≤ ∫ t : ℝ, (‖coherent xp t‖ ^ 2 + ‖f t‖ ^ 2) / 2 := by
          refine integral_mono hprod_int ((hc_sq.add hf_sq).div_const 2) fun t => ?_
          nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]
    _ = ((∫ t : ℝ, ‖coherent xp t‖ ^ 2) + (∫ t : ℝ, ‖f t‖ ^ 2)) / 2 := by
          rw [integral_div, integral_add hc_sq hf_sq]
    _ = 1 := by rw [hc_norm, hf_norm]; norm_num

private lemma h3_sqrt_husimi_le_one {f : Wavefunction} (hf : IsWavefunction f) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi f xp) ≤ 1 := by
  rw [d_sqrt_pureHusimi_eq]
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  calc
    ‖d_B f xp‖ / Real.sqrt (2 * Real.pi) ≤ 1 / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_right (h3_norm_B_le_one hf xp) (Real.sqrt_nonneg _)
    _ ≤ 1 := (div_le_one (by positivity)).mpr h1

private lemma h3_S_upper_bound {f : Wavefunction} (hf : IsWavefunction f)
    (hQ : Integrable (fun x : PhaseSpace => Real.sqrt (pureHusimi f x)) volume)
    (hYint : Integrable (fun x : PhaseSpace =>
      Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * Real.sqrt (pureHusimi f x)) volume)
    (hYle : (∫ x : PhaseSpace,
      Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * Real.sqrt (pureHusimi f x)) ≤
      8 * Real.exp (10 ^ 12 / 128000000) * (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x))) :
    (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ≤ (10 : ℝ) ^ 27 := by
  set S : ℝ := ∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)
  have hS_nn : 0 ≤ S := integral_nonneg fun _ => Real.sqrt_nonneg _
  let R0 : ℝ := 2 * (10 : ℝ) ^ 12
  let B0 : Set PhaseSpace := {x | Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) ≤ R0}
  have hB0_meas : MeasurableSet B0 :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  -- Tail outside B0 is at most S / 2
  have htail_le : (∫ x in B0ᶜ, Real.sqrt (pureHusimi f x)) ≤ S / 2 := by
    have hmarkov : (∫ x in B0ᶜ, Real.sqrt (pureHusimi f x)) ≤
        Real.exp (-(R0 / 128000000)) *
          ∫ x : PhaseSpace, Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) *
            Real.sqrt (pureHusimi f x) := by
      rw [← integral_indicator hB0_meas.compl, ← integral_const_mul]
      refine integral_mono (hQ.indicator hB0_meas.compl) (hYint.const_mul _) fun x => ?_
      by_cases hx : x ∈ B0ᶜ
      · rw [Set.indicator_of_mem hx]
        have hgt : R0 < Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) := not_le.mp hx
        have h1 : (1 : ℝ) ≤ Real.exp (-(R0 / 128000000)) *
            Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        calc
          Real.sqrt (pureHusimi f x) = 1 * Real.sqrt (pureHusimi f x) := (one_mul _).symm
          _ ≤ (Real.exp (-(R0 / 128000000)) *
                Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000)) *
                Real.sqrt (pureHusimi f x) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = Real.exp (-(R0 / 128000000)) *
                (Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) *
                  Real.sqrt (pureHusimi f x)) := by ring
      · rw [Set.indicator_of_notMem hx]
        positivity
    have hexp_half : 8 * Real.exp (-(R0 / 128000000) + 10 ^ 12 / 128000000) ≤ 1 / 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he4 : (16 : ℝ) ≤ Real.exp 4 := by
        have h4 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
        rw [← Real.exp_nat_mul] at h4
        norm_num at h4 ⊢
        exact h4
      have hneg : -(R0 / 128000000) + 10 ^ 12 / 128000000 ≤ -4 := by dsimp only [R0]; norm_num
      have hle : Real.exp (-(R0 / 128000000) + 10 ^ 12 / 128000000) ≤ Real.exp (-4) :=
        Real.exp_le_exp.mpr hneg
      rw [Real.exp_neg] at hle
      have hinv : (Real.exp 4)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he4
      linarith
    calc
      (∫ x in B0ᶜ, Real.sqrt (pureHusimi f x))
          ≤ Real.exp (-(R0 / 128000000)) * (8 * Real.exp (10 ^ 12 / 128000000) * S) :=
            hmarkov.trans (mul_le_mul_of_nonneg_left hYle (Real.exp_pos _).le)
      _ = (8 * Real.exp (-(R0 / 128000000) + 10 ^ 12 / 128000000)) * S := by
            rw [Real.exp_add]; ring
      _ ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hexp_half hS_nn
      _ = S / 2 := by ring
  -- Integral inside B0 is bounded by volume of [-2*R0, 2*R0]^2 = 16 * R0^2
  let Qbox : Set PhaseSpace := Set.Icc (-(2 * R0)) (2 * R0) ×ˢ Set.Icc (-(2 * R0)) (2 * R0)
  have hB0_sub : B0 ⊆ Qbox := by
    intro x hx
    have hsq : (x.1 ^ 2 + x.2 ^ 2) / 2 ≤ R0 ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hx1 : x.1 ^ 2 ≤ (2 * R0) ^ 2 := by nlinarith [sq_nonneg x.2, sq_nonneg R0]
    have hx2 : x.2 ^ 2 ≤ (2 * R0) ^ 2 := by nlinarith [sq_nonneg x.1, sq_nonneg R0]
    have hR0_nn : 0 ≤ 2 * R0 := by dsimp only [R0]; positivity
    have hx1' : |x.1| ≤ 2 * R0 := by
      have h := sq_le_sq.mp hx1
      rwa [abs_of_nonneg hR0_nn] at h
    have hx2' : |x.2| ≤ 2 * R0 := by
      have h := sq_le_sq.mp hx2
      rwa [abs_of_nonneg hR0_nn] at h
    exact ⟨abs_le.mp hx1', abs_le.mp hx2'⟩
  have hQbox_meas : MeasurableSet Qbox := measurableSet_Icc.prod measurableSet_Icc
  have hQbox_vol : (volume Qbox).toReal = (4 * R0) ^ 2 := by
    dsimp only [Qbox]
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, ENNReal.toReal_ofReal (by dsimp only [R0]; positivity)]
    ring
  have hQbox_fin : volume Qbox ≠ ⊤ := by
    dsimp only [Qbox]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hcore_le : (∫ x in B0, Real.sqrt (pureHusimi f x)) ≤ (4 * R0) ^ 2 := by
    have h1 : (∫ x in B0, Real.sqrt (pureHusimi f x)) ≤ ∫ x in Qbox, Real.sqrt (pureHusimi f x) :=
      setIntegral_mono_set hQ.integrableOn (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        (Eventually.of_forall hB0_sub)
    have h2 : (∫ x in Qbox, Real.sqrt (pureHusimi f x)) ≤ ∫ _ in Qbox, (1 : ℝ) := by
      refine setIntegral_mono_on hQ.integrableOn (integrableOn_const hQbox_fin) hQbox_meas fun x _ => ?_
      exact h3_sqrt_husimi_le_one hf x
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hQbox_vol] at h2
    exact h1.trans h2
  have hsplit : (∫ x in B0, Real.sqrt (pureHusimi f x)) +
      (∫ x in B0ᶜ, Real.sqrt (pureHusimi f x)) = S :=
    integral_add_compl hB0_meas hQ
  have hR0_val : 2 * (4 * R0) ^ 2 ≤ (10 : ℝ) ^ 27 := by dsimp only [R0]; norm_num
  linarith

private lemma h3_A_ge_quarter {u : Wavefunction} (hu : IsWavefunction u)
    (hQu : Integrable (fun x : PhaseSpace => Real.sqrt (pureHusimi u x)) volume) :
    (1 / 4 : ℝ) ≤ (∫ x : PhaseSpace, Real.sqrt (pureHusimi u x)) ^ 2 / (8 * Real.pi) := by
  have hBu : Integrable (d_B u) volume := d_integrable_B_of_sqrt_pureHusimi hu.1 hQu
  have hl2 := d_l2_norm_le_of_B_integrable hu.1 hBu
  rw [hu.2] at hl2
  have hMB : (∫ yq : PhaseSpace, ‖d_B u yq‖) =
      Real.sqrt (2 * Real.pi) * (∫ yq : PhaseSpace, Real.sqrt (pureHusimi u yq)) := by
    have hpt : (fun yq : PhaseSpace => ‖d_B u yq‖) =
        fun yq : PhaseSpace => Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi u yq) := by
      ext yq
      rw [d_sqrt_pureHusimi_eq, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [hpt, integral_const_mul]
  rw [hMB, mul_pow, Real.sq_sqrt (by positivity)] at hl2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsimpl : (2 * Real.pi) * (∫ yq : PhaseSpace, Real.sqrt (pureHusimi u yq)) ^ 2 / (2 * Real.pi) ^ 2 =
      4 * ((∫ yq : PhaseSpace, Real.sqrt (pureHusimi u yq)) ^ 2 / (8 * Real.pi)) := by
    field_simp [hpi.ne']
    ring
  linarith

private lemma h3_l2_tri (u v : Wavefunction) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Real.sqrt (∫ t : ℝ, Complex.normSq (u t + v t)) ≤
      Real.sqrt (∫ t : ℝ, Complex.normSq (u t)) + Real.sqrt (∫ t : ℝ, Complex.normSq (v t)) := by
  have hu2 : Integrable (fun t : ℝ => ‖u t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hv2 : Integrable (fun t : ℝ => ‖v t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have huv_prod : Integrable (fun t : ℝ => ‖u t‖ * ‖v t‖) volume := by
    refine ((hu2.add hv2).div_const 2).mono' (hu.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm)
      (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖u t‖ - ‖v t‖)]
  have hcs : (∫ t : ℝ, ‖u t‖ * ‖v t‖) ≤
      Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) * Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) := by
    set A := Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2)
    set B := Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = ∫ t : ℝ, ‖u t‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hB2 : B ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    by_cases hA0 : A = 0
    · have hu0 : (∫ t : ℝ, ‖u t‖ ^ 2) = 0 := by rw [← hA2, hA0]; ring
      have hae0 : (fun t : ℝ => ‖u t‖ ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu2).mp hu0
      have hprod0 : (fun t : ℝ => ‖u t‖ * ‖v t‖) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae0] with t ht
        dsimp only [Pi.zero_apply] at ht ⊢
        rw [sq_eq_zero_iff.mp ht, zero_mul]
      rw [integral_congr_ae hprod0, integral_zero, hA0, zero_mul]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      by_cases hB0 : B = 0
      · have hv0 : (∫ t : ℝ, ‖v t‖ ^ 2) = 0 := by rw [← hB2, hB0]; ring
        have hae0 : (fun t : ℝ => ‖v t‖ ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv2).mp hv0
        have hprod0 : (fun t : ℝ => ‖u t‖ * ‖v t‖) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
          filter_upwards [hae0] with t ht
          dsimp only [Pi.zero_apply] at ht ⊢
          rw [sq_eq_zero_iff.mp ht, mul_zero]
        rw [integral_congr_ae hprod0, integral_zero, hB0, mul_zero]
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have h0 : 0 ≤ ∫ t : ℝ, (B * ‖u t‖ - A * ‖v t‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun t : ℝ => (B * ‖u t‖ - A * ‖v t‖) ^ 2) =
            fun t : ℝ => (B ^ 2 * ‖u t‖ ^ 2 + A ^ 2 * ‖v t‖ ^ 2) - (2 * A * B) * (‖u t‖ * ‖v t‖) := by
          ext t; ring
        have hsum_uv : Integrable (fun t : ℝ => B ^ 2 * ‖u t‖ ^ 2 + A ^ 2 * ‖v t‖ ^ 2) volume :=
          (hu2.const_mul (B ^ 2)).add (hv2.const_mul (A ^ 2))
        rw [hexp, integral_sub hsum_uv (huv_prod.const_mul (2 * A * B)),
          integral_add (hu2.const_mul (B ^ 2)) (hv2.const_mul (A ^ 2)),
          integral_const_mul, integral_const_mul, integral_const_mul, ← hA2, ← hB2] at h0
        nlinarith [mul_pos hA_pos hB_pos]
  simp_rw [Complex.normSq_eq_norm_sq]
  have hlhs_le : (∫ t : ℝ, ‖u t + v t‖ ^ 2) ≤
      (Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) + Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) ^ 2 := by
    have hstep1 : (∫ t : ℝ, ‖u t + v t‖ ^ 2) ≤
        ∫ t : ℝ, (‖u t‖ ^ 2 + ‖v t‖ ^ 2 + 2 * (‖u t‖ * ‖v t‖)) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hu2.add hv2).add (huv_prod.const_mul 2)) (Eventually.of_forall fun t => ?_)
      dsimp only
      have ht := norm_add_le (u t) (v t)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith
    have hsum2 : Integrable (fun t : ℝ => ‖u t‖ ^ 2 + ‖v t‖ ^ 2) volume := hu2.add hv2
    rw [integral_add hsum2 (huv_prod.const_mul 2), integral_add hu2 hv2, integral_const_mul] at hstep1
    have hrhs : (Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) + Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) ^ 2 =
        (∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖v t‖ ^ 2) +
          2 * (Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) * Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) := by
      ring_nf
      rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    linarith
  calc
    Real.sqrt (∫ t : ℝ, ‖u t + v t‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) + Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hlhs_le
    _ = Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) + Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma h3_l2_cauchy_schwarz {u v : Wavefunction} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ t : ℝ, ‖u t‖ * ‖v t‖) ≤
      Real.sqrt (∫ t : ℝ, Complex.normSq (u t)) * Real.sqrt (∫ t : ℝ, Complex.normSq (v t)) := by
  have hu2 : Integrable (fun t : ℝ => ‖u t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hv2 : Integrable (fun t : ℝ => ‖v t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have huv_prod : Integrable (fun t : ℝ => ‖u t‖ * ‖v t‖) volume := by
    refine ((hu2.add hv2).div_const 2).mono' (hu.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm)
      (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖u t‖ - ‖v t‖)]
  simp_rw [Complex.normSq_eq_norm_sq]
  set A := Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2)
  set B := Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∫ t : ℝ, ‖u t‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hB2 : B ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  by_cases hA0 : A = 0
  · have hu0 : (∫ t : ℝ, ‖u t‖ ^ 2) = 0 := by rw [← hA2, hA0]; ring
    have hae0 : (fun t : ℝ => ‖u t‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu2).mp hu0
    have hprod0 : (fun t : ℝ => ‖u t‖ * ‖v t‖) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
      filter_upwards [hae0] with t ht
      dsimp only [Pi.zero_apply] at ht ⊢
      rw [sq_eq_zero_iff.mp ht, zero_mul]
    rw [integral_congr_ae hprod0, integral_zero, hA0, zero_mul]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    by_cases hB0 : B = 0
    · have hv0 : (∫ t : ℝ, ‖v t‖ ^ 2) = 0 := by rw [← hB2, hB0]; ring
      have hae0 : (fun t : ℝ => ‖v t‖ ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv2).mp hv0
      have hprod0 : (fun t : ℝ => ‖u t‖ * ‖v t‖) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae0] with t ht
        dsimp only [Pi.zero_apply] at ht ⊢
        rw [sq_eq_zero_iff.mp ht, mul_zero]
      rw [integral_congr_ae hprod0, integral_zero, hB0, mul_zero]
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have h0 : 0 ≤ ∫ t : ℝ, (B * ‖u t‖ - A * ‖v t‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun t : ℝ => (B * ‖u t‖ - A * ‖v t‖) ^ 2) =
          fun t : ℝ => (B ^ 2 * ‖u t‖ ^ 2 + A ^ 2 * ‖v t‖ ^ 2) - (2 * A * B) * (‖u t‖ * ‖v t‖) := by
        ext t; ring
      have hsum_uv : Integrable (fun t : ℝ => B ^ 2 * ‖u t‖ ^ 2 + A ^ 2 * ‖v t‖ ^ 2) volume :=
        (hu2.const_mul (B ^ 2)).add (hv2.const_mul (A ^ 2))
      rw [hexp, integral_sub hsum_uv (huv_prod.const_mul (2 * A * B)),
        integral_add (hu2.const_mul (B ^ 2)) (hv2.const_mul (A ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul, ← hA2, ← hB2] at h0
      nlinarith [mul_pos hA_pos hB_pos]

private lemma h3_pi_wigner_zero_abs_le_one {u : Wavefunction} (hu : IsWavefunction u) :
    |Real.pi * pureWigner u 0| ≤ 1 := by
  have hneg : MemLp (fun t : ℝ => u (-t)) 2 volume := by
    simpa [Function.comp_def] using hu.1.comp_measurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0)
  have hu2 : Integrable (fun t : ℝ => ‖u t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hu.1.aestronglyMeasurable).1 hu.1
  have hneg2 : Integrable (fun t : ℝ => ‖u (-t)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hneg.aestronglyMeasurable).1 hneg
  have hprod : Integrable (fun t : ℝ => ‖u t‖ * ‖u (-t)‖) volume := by
    refine ((hu2.add hneg2).div_const 2).mono'
      (hu.1.aestronglyMeasurable.norm.mul hneg.aestronglyMeasurable.norm)
      (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖u t‖ - ‖u (-t)‖)]
  have hw : Real.pi * pureWigner u 0 = (∫ t : ℝ, conj (u t) * u (-t)).re := by
    simp [pureWigner, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [hw]
  have hnorm : (∫ t : ℝ, ‖u t‖ ^ 2) = 1 := by simpa [Complex.normSq_eq_norm_sq] using hu.2
  calc
    |(∫ t : ℝ, conj (u t) * u (-t)).re|
        ≤ ‖∫ t : ℝ, conj (u t) * u (-t)‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t : ℝ, ‖conj (u t) * u (-t)‖ := norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖u t‖ * ‖u (-t)‖ := by simp_rw [norm_mul, Complex.norm_conj]
    _ ≤ ∫ t : ℝ, (‖u t‖ ^ 2 + ‖u (-t)‖ ^ 2) / 2 := by
          refine integral_mono hprod ((hu2.add hneg2).div_const 2) fun t => ?_
          nlinarith [sq_nonneg (‖u t‖ - ‖u (-t)‖)]
    _ = ((∫ t : ℝ, ‖u t‖ ^ 2) + (∫ t : ℝ, ‖u (-t)‖ ^ 2)) / 2 := by
          rw [integral_div, integral_add hu2 hneg2]
    _ = 1 := by rw [integral_neg_eq_self (fun t : ℝ => ‖u t‖ ^ 2), hnorm]; norm_num

private lemma h3_pi_wigner_zero_diff_le {f g : Wavefunction}
    (hf : IsWavefunction f) (hg : IsWavefunction g) :
    |Real.pi * pureWigner f 0 - Real.pi * pureWigner g 0| ≤
      2 * Real.sqrt (∫ t : ℝ, Complex.normSq (f t - g t)) := by
  have hfn : MemLp (fun t : ℝ => f (-t)) 2 volume := by
    simpa [Function.comp_def] using hf.1.comp_measurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0)
  have hgn : MemLp (fun t : ℝ => g (-t)) 2 volume := by
    simpa [Function.comp_def] using hg.1.comp_measurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0)
  have hint_pair : ∀ (u v : Wavefunction), MemLp u 2 volume → MemLp v 2 volume →
      Integrable (fun t : ℝ => conj (u t) * v t) volume := by
    intro u v hu hv
    have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
    have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
    refine ((hu2.add hv2).div_const 2).mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
        hv.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖u t‖ - ‖v t‖)]
  have hwf : Real.pi * pureWigner f 0 = (∫ t : ℝ, conj (f t) * f (-t)).re := by
    simp [pureWigner, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hwg : Real.pi * pureWigner g 0 = (∫ t : ℝ, conj (g t) * g (-t)).re := by
    simp [pureWigner, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [hwf, hwg, ← Complex.sub_re, ← integral_sub (hint_pair f _ hf.1 hfn) (hint_pair g _ hg.1 hgn)]
  have hsplit : (fun t : ℝ => conj (f t) * f (-t) - conj (g t) * g (-t)) =
      fun t : ℝ => conj (f t - g t) * f (-t) + conj (g t) * (f (-t) - g (-t)) := by
    ext t; simp [map_sub]; ring
  have hfg_mem : MemLp (fun t : ℝ => f t - g t) 2 volume := hf.1.sub hg.1
  have hfgn_mem : MemLp (fun t : ℝ => f (-t) - g (-t)) 2 volume := hfn.sub hgn
  have h1_int := hint_pair (fun t => f t - g t) (fun t => f (-t)) hfg_mem hfn
  have h2_int := hint_pair g (fun t => f (-t) - g (-t)) hg.1 hfgn_mem
  have hcs1 := h3_l2_cauchy_schwarz hfg_mem hfn
  have hcs2 := h3_l2_cauchy_schwarz hg.1 hfgn_mem
  have hfn_norm : (∫ t : ℝ, Complex.normSq (f (-t))) = 1 := by
    rw [integral_neg_eq_self (fun t : ℝ => Complex.normSq (f t)), hf.2]
  have hdn_norm : (∫ t : ℝ, Complex.normSq (f (-t) - g (-t))) =
      ∫ t : ℝ, Complex.normSq (f t - g t) :=
    integral_neg_eq_self (fun t : ℝ => Complex.normSq (f t - g t)) volume
  rw [hfn_norm, Real.sqrt_one, mul_one] at hcs1
  rw [hg.2, Real.sqrt_one, one_mul, hdn_norm] at hcs2
  calc
    |(∫ t : ℝ, (conj (f t) * f (-t) - conj (g t) * g (-t))).re|
        ≤ ‖∫ t : ℝ, (conj (f t) * f (-t) - conj (g t) * g (-t))‖ := Complex.abs_re_le_norm _
    _ = ‖(∫ t : ℝ, conj (f t - g t) * f (-t)) + (∫ t : ℝ, conj (g t) * (f (-t) - g (-t)))‖ := by
          rw [hsplit, integral_add h1_int h2_int]
    _ ≤ ‖∫ t : ℝ, conj (f t - g t) * f (-t)‖ + ‖∫ t : ℝ, conj (g t) * (f (-t) - g (-t))‖ :=
          norm_add_le _ _
    _ ≤ (∫ t : ℝ, ‖conj (f t - g t) * f (-t)‖) + (∫ t : ℝ, ‖conj (g t) * (f (-t) - g (-t))‖) :=
          add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    _ = (∫ t : ℝ, ‖f t - g t‖ * ‖f (-t)‖) + (∫ t : ℝ, ‖g t‖ * ‖f (-t) - g (-t)‖) := by
          simp_rw [norm_mul, Complex.norm_conj]
    _ ≤ Real.sqrt (∫ t : ℝ, Complex.normSq (f t - g t)) +
          Real.sqrt (∫ t : ℝ, Complex.normSq (f t - g t)) := add_le_add hcs1 hcs2
    _ = 2 * Real.sqrt (∫ t : ℝ, Complex.normSq (f t - g t)) := by ring

private lemma h3_eta_le_inv_pow90 {n : ℕ} (hn : 10 ^ 26 ≤ n) :
    Real.exp (-Real.sqrt (n : ℝ) / 1024000000) ≤ ((10 : ℝ) ^ 90)⁻¹ := by
  have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt (n : ℝ) := by
    have h1 : ((10 : ℝ) ^ 13) ^ 2 ≤ (n : ℝ) := by
      have hn' : ((10 ^ 26 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      norm_num at hn' ⊢
      linarith
    calc
      (10 : ℝ) ^ 13 = Real.sqrt (((10 : ℝ) ^ 13) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1
  have h9000 : (9000 : ℝ) ≤ Real.sqrt (n : ℝ) / 1024000000 := by linarith
  have h300 : (300 : ℝ) ≤ Real.sqrt (n : ℝ) / 1024000000 := by linarith
  have h2_300 : (10 : ℝ) ^ 90 ≤ (2 : ℝ) ^ 300 := by
    have hbase : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
    have hpow := pow_le_pow_left₀ (by positivity) hbase 30
    calc
      (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 3) ^ 30 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ 10) ^ 30 := hpow
      _ = (2 : ℝ) ^ 300 := by rw [← pow_mul]
  have he300 : (2 : ℝ) ^ 300 ≤ Real.exp 300 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num) he1 300
    rw [← Real.exp_nat_mul] at hpow
    simpa using hpow
  have hexp_ge : (10 : ℝ) ^ 90 ≤ Real.exp (Real.sqrt (n : ℝ) / 1024000000) :=
    h2_300.trans (he300.trans (Real.exp_le_exp.mpr h300))
  have hneg : -Real.sqrt (n : ℝ) / 1024000000 = -(Real.sqrt (n : ℝ) / 1024000000) := by ring
  rw [hneg, Real.exp_neg]
  exact inv_anti₀ (by positivity) hexp_ge

private lemma h3_unnorm_approx {f : Wavefunction}
    (hf : IsWavefunction f ∧ Integrable (fun x : PhaseSpace => Real.sqrt (pureHusimi f x)) volume)
    (hYint : Integrable (fun x : PhaseSpace =>
      Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * Real.sqrt (pureHusimi f x)) volume)
    (hYle : (∫ x : PhaseSpace,
      Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * Real.sqrt (pureHusimi f x)) ≤
      8 * Real.exp (10 ^ 12 / 128000000) * (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)))
    {n : ℕ} (hn : 10 ^ 26 ≤ n) :
    ∃ (α : ℕ → ℂ),
      let φ0 : Wavefunction := fun t =>
        ∑ k ∈ Finset.range (n + 1), α k * (d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))
      MemLp φ0 2 volume ∧ Integrable (d_B φ0) volume ∧
        (∫ xp : PhaseSpace, ‖d_B (fun t => f t - φ0 t) xp‖) ≤
          20 * Real.exp (-Real.sqrt (n : ℝ) / 1024000000) * (∫ x : PhaseSpace, ‖d_B f x‖) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set S : ℝ := ∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)
  have hBf : Integrable (d_B f) volume := d_integrable_B_of_sqrt_pureHusimi hf.1.1 hf.2
  set M_B : ℝ := ∫ x : PhaseSpace, ‖d_B f x‖
  have hMB_eq : M_B = Real.sqrt (2 * Real.pi) * S := by
    have hpt : (fun x : PhaseSpace => ‖d_B f x‖) =
        fun x : PhaseSpace => Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f x) := by
      ext x; rw [d_sqrt_pureHusimi_eq, mul_div_cancel₀ _ hsqrt2pi_pos.ne']
    rw [show M_B = ∫ x : PhaseSpace, ‖d_B f x‖ from rfl, hpt, integral_const_mul]
  set η : ℝ := Real.exp (-Real.sqrt (n : ℝ) / 1024000000)
  have hsqrt_n : (10 : ℝ) ^ 13 ≤ Real.sqrt (n : ℝ) := by
    have hn' : ((10 ^ 26 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      (10 : ℝ) ^ 13 = Real.sqrt (((10 : ℝ) ^ 13) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by norm_num at hn' ⊢; linarith)
  -- Define spatial cutoff disk B_R with R = √n / 4
  set R : ℝ := Real.sqrt (n : ℝ) / 4
  let B_R : Set PhaseSpace := {yq | Real.sqrt ((yq.1 ^ 2 + yq.2 ^ 2) / 2) ≤ R}
  have hBR_meas : MeasurableSet B_R := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hBR_sq : ∀ yq ∈ B_R, yq.1 ^ 2 + yq.2 ^ 2 ≤ (n : ℝ) / 8 := by
    intro yq hyq
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hyq 2
    rw [Real.sq_sqrt (by positivity)] at h1
    have hR2 : R ^ 2 = (n : ℝ) / 16 := by
      dsimp only [R]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    linarith
  let F_R : PhaseSpace → ℂ := B_R.indicator (d_B f)
  let F_out : PhaseSpace → ℂ := B_Rᶜ.indicator (d_B f)
  have hFR_int : Integrable F_R volume := hBf.indicator hBR_meas
  have hFout_int : Integrable F_out volume := hBf.indicator hBR_meas.compl
  -- Define degree-n Hermite-Gaussian approximation φ0
  let coeff (k : ℕ) (yq : PhaseSpace) : ℂ :=
    ((Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((yq.1 ^ 2 + yq.2 ^ 2) / 4)) : ℝ) : ℂ) *
      ((((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) ^ k) / (k.factorial : ℂ))
  let α : ℕ → ℂ := fun k => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F_R yq * coeff k yq
  let φ0 : Wavefunction := fun t =>
    ∑ k ∈ Finset.range (n + 1), α k * (d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))
  have hφ0_mem : MemLp φ0 2 volume :=
    memLp_finsetSum (Finset.range (n + 1)) fun k _ =>
      (d_polyGauss_memLp (d_hermite_isPolyGauss k)).const_mul (α k)
  have hBφ0_int : Integrable (d_B φ0) volume := by
    have heq : d_B φ0 = fun xp => ∑ k ∈ Finset.range (n + 1),
        α k * d_B (fun t => d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp := by
      ext xp
      dsimp only [φ0]
      rw [d_B_sum (Finset.range (n + 1)) _
        (fun k _ => (d_polyGauss_memLp (d_hermite_isPolyGauss k)).const_mul (α k)) xp]
      simp_rw [d_B_const_mul]
    rw [heq]
    exact integrable_finsetSum (Finset.range (n + 1)) fun k _ =>
      (d_B_hermite_gauss_integrable k).const_mul (α k)
  -- Integrability of F_R * coeff k (bounded continuous multiplier on B_R)
  have hFR_coeff_int : ∀ k : ℕ, Integrable (fun yq : PhaseSpace => F_R yq * coeff k yq) volume := by
    intro k
    have hcont_c : Continuous (coeff k) := by dsimp only [coeff]; fun_prop
    set Ck : ℝ := Real.rpow Real.pi (-(1 : ℝ) / 4) * (Real.sqrt ((n : ℝ) / 8) ^ k / (k.factorial : ℝ))
    refine (hFR_int.norm.mul_const Ck).mono' (hFR_int.aestronglyMeasurable.mul hcont_c.aestronglyMeasurable)
      (Eventually.of_forall fun yq => ?_)
    by_cases hyq : yq ∈ B_R
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      dsimp only [coeff, Ck]
      have hrp_nn : 0 ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_nonneg hpi.le _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hrp_nn (Real.exp_pos _).le),
        norm_div, norm_pow, Complex.norm_natCast]
      have hexp1 : Real.exp (-((yq.1 ^ 2 + yq.2 ^ 2) / 4)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg yq.1, sq_nonneg yq.2])
      have hu_norm : ‖(yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)‖ ≤ Real.sqrt ((n : ℝ) / 8) := by
        have hsq : ‖(yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)‖ ^ 2 = yq.1 ^ 2 + yq.2 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
        calc
          ‖(yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)‖
              = Real.sqrt (‖(yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt (yq.1 ^ 2 + yq.2 ^ 2) := by rw [hsq]
          _ ≤ Real.sqrt ((n : ℝ) / 8) := Real.sqrt_le_sqrt (hBR_sq yq hyq)
      have hfac_le : Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((yq.1 ^ 2 + yq.2 ^ 2) / 4)) ≤
          Real.rpow Real.pi (-(1 : ℝ) / 4) := by
        calc
          Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.exp (-((yq.1 ^ 2 + yq.2 ^ 2) / 4))
              ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) * 1 := mul_le_mul_of_nonneg_left hexp1 hrp_nn
          _ = Real.rpow Real.pi (-(1 : ℝ) / 4) := mul_one _
      have hpow_le : ‖(yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)‖ ^ k / (k.factorial : ℝ) ≤
          Real.sqrt ((n : ℝ) / 8) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu_norm k) (by positivity)
      exact mul_le_mul hfac_le hpow_le (by positivity) hrp_nn
    · dsimp only [F_R]
      rw [Set.indicator_of_notMem hyq, zero_mul, norm_zero, zero_mul]
  -- Formula for d_B φ0 xp as integral against d_B (h3_cohPoly n yq) xp
  have hBφ0_eq : ∀ xp : PhaseSpace,
      d_B φ0 xp = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, F_R yq * d_B (h3_cohPoly n yq) xp := by
    intro xp
    dsimp only [φ0]
    rw [d_B_sum (Finset.range (n + 1)) _
      (fun k _ => (d_polyGauss_memLp (d_hermite_isPolyGauss k)).const_mul (α k)) xp]
    simp_rw [d_B_const_mul]
    dsimp only [α]
    have h1 :
        (∑ k ∈ Finset.range (n + 1),
          ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ yq : PhaseSpace, F_R yq * coeff k yq) *
            d_B (fun t => d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∑ k ∈ Finset.range (n + 1),
            ∫ yq : PhaseSpace,
              (F_R yq * coeff k yq) *
                d_B (fun t => d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← integral_mul_const]
    rw [h1, ← integral_finsetSum (Finset.range (n + 1)) fun k _ => (hFR_coeff_int k).mul_const _]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun yq => ?_)
    dsimp only
    have hcohP : d_B (h3_cohPoly n yq) xp =
        ∑ k ∈ Finset.range (n + 1),
          coeff k yq * d_B (fun t => d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp := by
      unfold h3_cohPoly
      rw [d_B_const_mul,
        d_B_sum (Finset.range (n + 1)) _
          (fun k _ => (d_polyGauss_memLp (d_hermite_isPolyGauss k)).const_mul _) xp]
      simp_rw [d_B_const_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [coeff]; ring
    rw [hcohP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Pointwise norm bound on d_B (f - φ0) xp
  have hBdiff_pt : ∀ xp : PhaseSpace,
      ‖d_B (fun t => f t - φ0 t) xp‖ ≤
        (2 * Real.pi)⁻¹ * (∫ yq : PhaseSpace, ‖F_out yq‖ * ‖d_B (coherent yq) xp‖) +
        (2 * Real.pi)⁻¹ * (∫ yq : PhaseSpace, ‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖) := by
    intro xp
    have hrep := d_B_reproducing hf.1.1 xp
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hBf_rep : d_B f xp = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ yq : PhaseSpace, d_B f yq * d_B (coherent yq) xp := by
      rw [hrep]
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; ring
      rw [← hcast, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
    have hprod_int : ∀ (G : PhaseSpace → ℂ), Integrable G volume →
        Integrable (fun yq : PhaseSpace => G yq * d_B (coherent yq) xp) volume := by
      intro G hG
      have hcont : Continuous (fun yq : PhaseSpace => d_B (coherent yq) xp) := by
        have heq : (fun yq : PhaseSpace => d_B (coherent yq) xp) = fun yq =>
            Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
              Complex.exp (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * ((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) / 2) :=
          funext fun yq => h3_coh_factor yq xp
        rw [heq]; fun_prop
      refine hG.norm.mono' (hG.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Eventually.of_forall fun yq => ?_)
      rw [norm_mul, d_coherent_inner_norm]
      have he1 : Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (xp.1 - yq.1), sq_nonneg (xp.2 - yq.2)])
      nlinarith [norm_nonneg (G yq)]
    have hFR_poly_int : Integrable (fun yq : PhaseSpace => F_R yq * d_B (h3_cohPoly n yq) xp) volume := by
      have heq : (fun yq : PhaseSpace => F_R yq * d_B (h3_cohPoly n yq) xp) =
          fun yq => ∑ k ∈ Finset.range (n + 1),
            (F_R yq * coeff k yq) *
              d_B (fun t => d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp := by
        ext yq
        have hcohP : d_B (h3_cohPoly n yq) xp =
            ∑ k ∈ Finset.range (n + 1),
              coeff k yq * d_B (fun t => d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) xp := by
          unfold h3_cohPoly
          rw [d_B_const_mul,
            d_B_sum (Finset.range (n + 1)) _
              (fun k _ => (d_polyGauss_memLp (d_hermite_isPolyGauss k)).const_mul _) xp]
          simp_rw [d_B_const_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [coeff]; ring
        rw [hcohP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq]
      exact integrable_finsetSum (Finset.range (n + 1)) fun k _ => (hFR_coeff_int k).mul_const _
    have hsplit_F : (fun yq : PhaseSpace => d_B f yq * d_B (coherent yq) xp) =
        fun yq => F_out yq * d_B (coherent yq) xp + F_R yq * d_B (coherent yq) xp := by
      ext yq
      by_cases hyq : yq ∈ B_R
      · simp [F_R, F_out, hyq]
      · simp [F_R, F_out, hyq]
    have hdiff_eq : d_B (fun t => f t - φ0 t) xp =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ yq : PhaseSpace, F_out yq * d_B (coherent yq) xp) +
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          (∫ yq : PhaseSpace, F_R yq * (d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp)) := by
      rw [d_B_sub hf.1.1 hφ0_mem xp, hBf_rep, hBφ0_eq xp, hsplit_F,
        integral_add (hprod_int F_out hFout_int) (hprod_int F_R hFR_int), mul_add, add_sub_assoc,
        ← mul_sub, ← integral_sub (hprod_int F_R hFR_int) hFR_poly_int]
      congr 2
      refine integral_congr_ae (Eventually.of_forall fun yq => by ring)
    rw [hdiff_eq]
    have h1 : ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ yq : PhaseSpace, F_out yq * d_B (coherent yq) xp)‖ ≤
        (2 * Real.pi)⁻¹ * ∫ yq : PhaseSpace, ‖F_out yq‖ * ‖d_B (coherent yq) xp‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      calc
        ‖∫ yq : PhaseSpace, F_out yq * d_B (coherent yq) xp‖
            ≤ ∫ yq : PhaseSpace, ‖F_out yq * d_B (coherent yq) xp‖ := norm_integral_le_integral_norm _
        _ = ∫ yq : PhaseSpace, ‖F_out yq‖ * ‖d_B (coherent yq) xp‖ := by simp_rw [norm_mul]
    have h2 : ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          (∫ yq : PhaseSpace, F_R yq * (d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp))‖ ≤
        (2 * Real.pi)⁻¹ * ∫ yq : PhaseSpace, ‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      calc
        ‖∫ yq : PhaseSpace, F_R yq * (d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp)‖
            ≤ ∫ yq : PhaseSpace, ‖F_R yq * (d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp)‖ :=
              norm_integral_le_integral_norm _
        _ = ∫ yq : PhaseSpace, ‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖ := by
              simp_rw [norm_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- Tonelli bound on ∫ ‖d_B (f - φ0)‖ ≤ 20 * η * M_B
  have hBdiff_int : Integrable (d_B (fun t => f t - φ0 t)) volume := by
    have heq : d_B (fun t => f t - φ0 t) = fun xp => d_B f xp - d_B φ0 xp := by
      ext xp; exact d_B_sub hf.1.1 hφ0_mem xp
    rw [heq]; exact hBf.sub hBφ0_int
  have hFout_norm_le : (∫ yq : PhaseSpace, ‖F_out yq‖) ≤ 8 * η * M_B := by
    have hY_B_int : Integrable (fun x : PhaseSpace =>
        Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * ‖d_B f x‖) volume := by
      have heq : (fun x : PhaseSpace =>
          Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * ‖d_B f x‖) =
          fun x => Real.sqrt (2 * Real.pi) *
            (Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * Real.sqrt (pureHusimi f x)) := by
        ext x; rw [d_sqrt_pureHusimi_eq, mul_left_comm, mul_div_cancel₀ _ hsqrt2pi_pos.ne']
      rw [heq]; exact hYint.const_mul _
    have hY_B_le : (∫ x : PhaseSpace,
        Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * ‖d_B f x‖) ≤
        8 * Real.exp (10 ^ 12 / 128000000) * M_B := by
      have heq : (fun x : PhaseSpace =>
          Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * ‖d_B f x‖) =
          fun x => Real.sqrt (2 * Real.pi) *
            (Real.exp (Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2) / 128000000) * Real.sqrt (pureHusimi f x)) := by
        ext x; rw [d_sqrt_pureHusimi_eq, mul_left_comm, mul_div_cancel₀ _ hsqrt2pi_pos.ne']
      rw [heq, integral_const_mul, hMB_eq]
      nlinarith [mul_le_mul_of_nonneg_left hYle hsqrt2pi_pos.le]
    have hmarkov : (∫ yq : PhaseSpace, ‖F_out yq‖) ≤
        Real.exp (-(R / 128000000)) *
          ∫ yq : PhaseSpace, Real.exp (Real.sqrt ((yq.1 ^ 2 + yq.2 ^ 2) / 2) / 128000000) * ‖d_B f yq‖ := by
      rw [← integral_const_mul]
      refine integral_mono hFout_int.norm (hY_B_int.const_mul _) fun yq => ?_
      by_cases hyq : yq ∈ B_Rᶜ
      · dsimp only [F_out]
        rw [Set.indicator_of_mem hyq]
        have hgt : R < Real.sqrt ((yq.1 ^ 2 + yq.2 ^ 2) / 2) := not_le.mp hyq
        have h1 : (1 : ℝ) ≤ Real.exp (-(R / 128000000)) *
            Real.exp (Real.sqrt ((yq.1 ^ 2 + yq.2 ^ 2) / 2) / 128000000) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        calc
          ‖d_B f yq‖ = 1 * ‖d_B f yq‖ := (one_mul _).symm
          _ ≤ (Real.exp (-(R / 128000000)) *
                Real.exp (Real.sqrt ((yq.1 ^ 2 + yq.2 ^ 2) / 2) / 128000000)) * ‖d_B f yq‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = Real.exp (-(R / 128000000)) *
                (Real.exp (Real.sqrt ((yq.1 ^ 2 + yq.2 ^ 2) / 2) / 128000000) * ‖d_B f yq‖) := by ring
      · dsimp only [F_out]
        rw [Set.indicator_of_notMem hyq, norm_zero]
        positivity
    have hexp_le : Real.exp (-(R / 128000000) + 10 ^ 12 / 128000000) ≤ η := by
      dsimp only [η, R]
      apply Real.exp_le_exp.mpr
      linarith
    have hMB_nn : 0 ≤ M_B := integral_nonneg fun _ => norm_nonneg _
    calc
      (∫ yq : PhaseSpace, ‖F_out yq‖)
          ≤ Real.exp (-(R / 128000000)) * (8 * Real.exp (10 ^ 12 / 128000000) * M_B) :=
            hmarkov.trans (mul_le_mul_of_nonneg_left hY_B_le (Real.exp_pos _).le)
      _ = 8 * Real.exp (-(R / 128000000) + 10 ^ 12 / 128000000) * M_B := by rw [Real.exp_add]; ring
      _ ≤ 8 * η * M_B := by
            have h1 := mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 8)
            exact mul_le_mul_of_nonneg_right h1 hMB_nn
  have hFR_norm_le : (∫ yq : PhaseSpace, ‖F_R yq‖) ≤ M_B := by
    refine integral_mono hFR_int.norm hBf.norm fun yq => ?_
    by_cases hyq : yq ∈ B_R
    · simp [F_R, hyq]
    · simp [F_R, hyq, norm_nonneg]
  have hBdiff_le : (∫ xp : PhaseSpace, ‖d_B (fun t => f t - φ0 t) xp‖) ≤ 20 * η * M_B := by
    have hMB_nn : 0 ≤ M_B := integral_nonneg fun _ => norm_nonneg _
    have hm1 : AEMeasurable (fun p : PhaseSpace × PhaseSpace =>
        ENNReal.ofReal (‖F_out p.2‖ * ‖d_B (coherent p.2) p.1‖)) (volume.prod volume) := by
      have hc : Continuous (fun p : PhaseSpace × PhaseSpace => ‖d_B (coherent p.2) p.1‖) := by
        simp_rw [d_coherent_inner_norm]; fun_prop
      exact (hFout_int.norm.aemeasurable.comp_snd.mul hc.measurable.aemeasurable).ennreal_ofReal
    have hm2 : AEMeasurable (fun p : PhaseSpace × PhaseSpace =>
        ENNReal.ofReal (‖F_R p.2‖ * ‖d_B (coherent p.2) p.1 - d_B (h3_cohPoly n p.2) p.1‖))
        (volume.prod volume) := by
      have hc : Continuous (fun p : PhaseSpace × PhaseSpace =>
          ‖d_B (coherent p.2) p.1 - d_B (h3_cohPoly n p.2) p.1‖) := by
        have heq : (fun p : PhaseSpace × PhaseSpace =>
            d_B (coherent p.2) p.1 - d_B (h3_cohPoly n p.2) p.1) =
            fun p =>
              Complex.exp ((-((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 4 : ℝ) : ℂ)) *
                Complex.exp (((p.1.1 : ℂ) - Complex.I * (p.1.2 : ℂ)) *
                  ((p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ)) / 2) -
              Complex.exp ((-((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 4 : ℝ) : ℂ)) *
                ∑ k ∈ Finset.range (n + 1),
                  ((((p.1.1 : ℂ) - Complex.I * (p.1.2 : ℂ)) *
                    ((p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ)) / 2) ^ k / (k.factorial : ℂ)) := by
          ext p; rw [h3_coh_factor p.2 p.1, h3_cohPoly_B_eq n p.2 p.1]
        exact (Continuous.norm (by rw [heq]; fun_prop))
      exact (hFR_int.norm.aemeasurable.comp_snd.mul hc.measurable.aemeasurable).ennreal_ofReal
    have hpt_enn : ∀ xp : PhaseSpace,
        ENNReal.ofReal ‖d_B (fun t => f t - φ0 t) xp‖ ≤
          ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            (∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_out yq‖ * ‖d_B (coherent yq) xp‖)) +
          ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            (∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖)) := by
      intro xp
      have h1 := ENNReal.ofReal_le_ofReal (hBdiff_pt xp)
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)] at h1
      have hprod_out_int : Integrable (fun yq : PhaseSpace => ‖F_out yq‖ * ‖d_B (coherent yq) xp‖) volume := by
        have hc : Continuous (fun yq : PhaseSpace => ‖d_B (coherent yq) xp‖) := by
          simp_rw [d_coherent_inner_norm]; fun_prop
        refine hFout_int.norm.mono' (hFout_int.norm.aestronglyMeasurable.mul hc.aestronglyMeasurable)
          (Eventually.of_forall fun yq => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), d_coherent_inner_norm]
        have he1 : Real.exp (-(((xp.1 - yq.1) ^ 2 + (xp.2 - yq.2) ^ 2) / 4)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (xp.1 - yq.1), sq_nonneg (xp.2 - yq.2)])
        nlinarith [norm_nonneg (F_out yq)]
      have hprod_R_int : Integrable (fun yq : PhaseSpace =>
          ‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖) volume := by
        have hc : Continuous (fun yq : PhaseSpace => ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖) := by
          have heq : (fun yq : PhaseSpace => d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp) = fun yq =>
              Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
                Complex.exp (((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * ((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) / 2) -
              Complex.exp ((-((xp.1 ^ 2 + xp.2 ^ 2 + yq.1 ^ 2 + yq.2 ^ 2) / 4 : ℝ) : ℂ)) *
                ∑ k ∈ Finset.range (n + 1),
                  ((((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * ((yq.1 : ℂ) + Complex.I * (yq.2 : ℂ)) / 2) ^ k /
                    (k.factorial : ℂ)) := funext fun yq => by rw [h3_coh_factor yq xp, h3_cohPoly_B_eq n yq xp]
          exact Continuous.norm (by rw [heq]; fun_prop)
        refine (hFR_int.norm.mul_const (Real.exp (-(n : ℝ) / 4))).mono'
          (hFR_int.norm.aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall fun yq => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        by_cases hyq : yq ∈ B_R
        · have hpt := h3_coh_tail_pointwise n yq xp (hBR_sq yq hyq)
          have he1 : Real.exp (-(1 / 8 : ℝ) * (xp.1 ^ 2 + xp.2 ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [sq_nonneg xp.1, sq_nonneg xp.2])
          have hle : ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖ ≤ Real.exp (-(n : ℝ) / 4) := by
            nlinarith [Real.exp_pos (-(n : ℝ) / 4)]
          exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        · dsimp only [F_R]
          rw [Set.indicator_of_notMem hyq, norm_zero, zero_mul, zero_mul]
      rw [ofReal_integral_eq_lintegral_ofReal hprod_out_int (Eventually.of_forall fun _ => by positivity),
        ofReal_integral_eq_lintegral_ofReal hprod_R_int (Eventually.of_forall fun _ => by positivity)] at h1
      exact h1
    have ht1 :
        (∫⁻ xp : PhaseSpace, ∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_out yq‖ * ‖d_B (coherent yq) xp‖)) ≤
          ENNReal.ofReal (4 * Real.pi * (8 * η * M_B)) := by
      rw [lintegral_lintegral_swap hm1]
      calc
        (∫⁻ yq : PhaseSpace, ∫⁻ xp : PhaseSpace, ENNReal.ofReal (‖F_out yq‖ * ‖d_B (coherent yq) xp‖))
            = ∫⁻ yq : PhaseSpace, ENNReal.ofReal ‖F_out yq‖ * ENNReal.ofReal (4 * Real.pi) := by
              refine lintegral_congr fun yq => ?_
              have hsp : ∀ xp : PhaseSpace,
                  ENNReal.ofReal (‖F_out yq‖ * ‖d_B (coherent yq) xp‖) =
                    ENNReal.ofReal ‖F_out yq‖ * ENNReal.ofReal ‖d_B (coherent yq) xp‖ :=
                fun xp => ENNReal.ofReal_mul (norm_nonneg _)
              simp_rw [hsp]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                ← ofReal_integral_eq_lintegral_ofReal (d_coherent_inner_integrable yq).norm
                  (Eventually.of_forall fun _ => norm_nonneg _),
                d_coherent_inner_integral_norm yq]
        _ = (∫⁻ yq : PhaseSpace, ENNReal.ofReal ‖F_out yq‖) * ENNReal.ofReal (4 * Real.pi) :=
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (∫ yq : PhaseSpace, ‖F_out yq‖) * ENNReal.ofReal (4 * Real.pi) := by
              rw [ofReal_integral_eq_lintegral_ofReal hFout_int.norm (Eventually.of_forall fun _ => norm_nonneg _)]
        _ ≤ ENNReal.ofReal (8 * η * M_B) * ENNReal.ofReal (4 * Real.pi) :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hFout_norm_le) zero_le
        _ = ENNReal.ofReal (4 * Real.pi * (8 * η * M_B)) := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    have ht2 :
        (∫⁻ xp : PhaseSpace, ∫⁻ yq : PhaseSpace,
          ENNReal.ofReal (‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖)) ≤
          ENNReal.ofReal (8 * Real.pi * η * M_B) := by
      rw [lintegral_lintegral_swap hm2]
      have hexp_n : Real.exp (-(n : ℝ) / 4) ≤ η := by
        dsimp only [η]
        apply Real.exp_le_exp.mpr
        have hn1 : (16 : ℝ) ≤ (n : ℝ) := by
          have hn' : ((10 ^ 26 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          norm_num at hn' ⊢; linarith
        have hsqn : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 4 := by
          have h1 : (n : ℝ) ≤ ((n : ℝ) / 4) ^ 2 := by nlinarith
          calc
            Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) / 4) ^ 2) := Real.sqrt_le_sqrt h1
            _ = (n : ℝ) / 4 := Real.sqrt_sq (by positivity)
        linarith
      calc
        (∫⁻ yq : PhaseSpace, ∫⁻ xp : PhaseSpace,
            ENNReal.ofReal (‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖))
            ≤ ∫⁻ yq : PhaseSpace, ENNReal.ofReal ‖F_R yq‖ * ENNReal.ofReal (8 * Real.pi * η) := by
              refine lintegral_mono fun yq => ?_
              by_cases hyq : yq ∈ B_R
              · have hsp : ∀ xp : PhaseSpace,
                    ENNReal.ofReal (‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖) =
                      ENNReal.ofReal ‖F_R yq‖ *
                        ENNReal.ofReal ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖ :=
                  fun xp => ENNReal.ofReal_mul (norm_nonneg _)
                simp_rw [hsp]
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                exact (h3_coh_tail_lintegral n yq (hBR_sq yq hyq)).trans
                  (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp_n (by positivity)))
              · dsimp only [F_R]
                simp [Set.indicator_of_notMem hyq]
        _ = (∫⁻ yq : PhaseSpace, ENNReal.ofReal ‖F_R yq‖) * ENNReal.ofReal (8 * Real.pi * η) :=
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (∫ yq : PhaseSpace, ‖F_R yq‖) * ENNReal.ofReal (8 * Real.pi * η) := by
              rw [ofReal_integral_eq_lintegral_ofReal hFR_int.norm (Eventually.of_forall fun _ => norm_nonneg _)]
        _ ≤ ENNReal.ofReal M_B * ENNReal.ofReal (8 * Real.pi * η) :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hFR_norm_le) zero_le
        _ = ENNReal.ofReal (8 * Real.pi * η * M_B) := by
              rw [← ENNReal.ofReal_mul hMB_nn, mul_comm]
    have hlint_tot :
        (∫⁻ xp : PhaseSpace, ENNReal.ofReal ‖d_B (fun t => f t - φ0 t) xp‖) ≤
          ENNReal.ofReal (20 * η * M_B) := by
      have hm_outer1 : AEMeasurable (fun xp : PhaseSpace =>
          ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            ∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_out yq‖ * ‖d_B (coherent yq) xp‖)) volume :=
        (hm1.lintegral_prod_right').const_mul _
      calc
        (∫⁻ xp : PhaseSpace, ENNReal.ofReal ‖d_B (fun t => f t - φ0 t) xp‖)
            ≤ ∫⁻ xp : PhaseSpace,
                ((ENNReal.ofReal ((2 * Real.pi)⁻¹) *
                  (∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_out yq‖ * ‖d_B (coherent yq) xp‖))) +
                (ENNReal.ofReal ((2 * Real.pi)⁻¹) *
                  (∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖)))) :=
              lintegral_mono hpt_enn
        _ = (∫⁻ xp : PhaseSpace, ENNReal.ofReal ((2 * Real.pi)⁻¹) *
              (∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_out yq‖ * ‖d_B (coherent yq) xp‖))) +
            (∫⁻ xp : PhaseSpace, ENNReal.ofReal ((2 * Real.pi)⁻¹) *
              (∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖))) :=
              lintegral_add_left' hm_outer1 _
        _ = ENNReal.ofReal ((2 * Real.pi)⁻¹) *
              (∫⁻ xp : PhaseSpace, ∫⁻ yq : PhaseSpace, ENNReal.ofReal (‖F_out yq‖ * ‖d_B (coherent yq) xp‖)) +
            ENNReal.ofReal ((2 * Real.pi)⁻¹) *
              (∫⁻ xp : PhaseSpace, ∫⁻ yq : PhaseSpace,
                ENNReal.ofReal (‖F_R yq‖ * ‖d_B (coherent yq) xp - d_B (h3_cohPoly n yq) xp‖)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (4 * Real.pi * (8 * η * M_B)) +
            ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (8 * Real.pi * η * M_B) :=
              add_le_add (mul_le_mul_of_nonneg_left ht1 zero_le) (mul_le_mul_of_nonneg_left ht2 zero_le)
        _ = ENNReal.ofReal (20 * η * M_B) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              field_simp [hpi.ne']
              ring
    rw [← ofReal_integral_eq_lintegral_ofReal hBdiff_int.norm (Eventually.of_forall fun _ => norm_nonneg _)] at hlint_tot
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_tot
  exact ⟨α, hφ0_mem, hBφ0_int, hBdiff_le⟩

private lemma h3_ratio_bounds {f g : Wavefunction}
    (hf : IsWavefunction f ∧ Integrable (fun x : PhaseSpace => Real.sqrt (pureHusimi f x)) volume)
    (hg_wf : IsWavefunction g)
    (hQg_int : Integrable (fun x : PhaseSpace => Real.sqrt (pureHusimi g x)) volume)
    (hAf_pos : 0 < (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi))
    {η : ℝ} (hη_pos : 0 < η) (hη_tiny : η ≤ ((10 : ℝ) ^ 90)⁻¹)
    (hΔS_le : (∫ x : PhaseSpace, Real.sqrt (pureHusimi (fun t => f t - g t) x)) ≤
      (5 * (10 : ℝ) ^ 30 * η) * (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)))
    (hfg_l2 : Real.sqrt (∫ t : ℝ, Complex.normSq (f t - g t)) ≤ 2 * (10 : ℝ) ^ 30 * η) :
    0 < (∫ x : PhaseSpace, Real.sqrt (pureHusimi g x)) ^ 2 / (8 * Real.pi) ∧
      |(∫ x : PhaseSpace, |pureWigner f x|) /
          ((∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)) -
        (∫ x : PhaseSpace, |pureWigner g x|) /
          ((∫ x : PhaseSpace, Real.sqrt (pureHusimi g x)) ^ 2 / (8 * Real.pi))| ≤
          9 * ((10 : ℝ) ^ 60 * η) ∧
      |(max 0 (-(Real.pi * pureWigner f 0))) ^ 2 /
          ((∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ^ 2 / (8 * Real.pi)) -
        (max 0 (-(Real.pi * pureWigner g 0))) ^ 2 /
          ((∫ x : PhaseSpace, Real.sqrt (pureHusimi g x)) ^ 2 / (8 * Real.pi))| ≤
          12 * ((10 : ℝ) ^ 60 * η) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set S : ℝ := ∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)
  set S_g : ℝ := ∫ x : PhaseSpace, Real.sqrt (pureHusimi g x)
  set Δ_S : ℝ := ∫ x : PhaseSpace, Real.sqrt (pureHusimi (fun t => f t - g t) x)
  have hS_nn : 0 ≤ S := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hSg_nn : 0 ≤ S_g := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hg_mem : MemLp g 2 volume := hg_wf.1
  have hBf : Integrable (d_B f) volume := d_integrable_B_of_sqrt_pureHusimi hf.1.1 hf.2
  have hBg_int : Integrable (d_B g) volume := d_integrable_B_of_sqrt_pureHusimi hg_mem hQg_int
  have hB_fg_int : Integrable (d_B (fun t => f t - g t)) volume := by
    have heq : d_B (fun t => f t - g t) = fun xp => d_B f xp - d_B g xp := by
      ext xp; exact d_B_sub hf.1.1 hg_mem xp
    rw [heq]; exact hBf.sub hBg_int
  have hQ_fg_int : Integrable (fun x : PhaseSpace => Real.sqrt (pureHusimi (fun t => f t - g t) x)) volume :=
    d_integrable_sqrt_pureHusimi_of_B hB_fg_int
  have hSg_diff : |S_g - S| ≤ Δ_S := by
    have hfg_mem : MemLp (fun t : ℝ => f t - g t) 2 volume := hf.1.1.sub hg_mem
    have h1 : S ≤ S_g + Δ_S := by
      have hle : (∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)) ≤
          ∫ x : PhaseSpace, (Real.sqrt (pureHusimi g x) +
            Real.sqrt (pureHusimi (fun t => f t - g t) x)) := by
        refine integral_mono hf.2 (hQg_int.add hQ_fg_int) fun x => ?_
        have heq : f = fun t => g t + (f t - g t) := by ext t; ring
        have htri := b_sqrt_pureHusimi_add_le hg_mem hfg_mem x
        rwa [← heq] at htri
      rwa [integral_add hQg_int hQ_fg_int] at hle
    have h2 : S_g ≤ S + Δ_S := by
      have hle : (∫ x : PhaseSpace, Real.sqrt (pureHusimi g x)) ≤
          ∫ x : PhaseSpace, (Real.sqrt (pureHusimi f x) +
            Real.sqrt (pureHusimi (fun t => f t - g t) x)) := by
        refine integral_mono hQg_int (hf.2.add hQ_fg_int) fun x => ?_
        have heq : g = fun t => f t - (f t - g t) := by ext t; ring
        have htri := b_sqrt_pureHusimi_sub_le hf.1.1 hfg_mem x
        rwa [← heq] at htri
      rwa [integral_add hf.2 hQ_fg_int] at hle
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h5_30_eta : 5 * (10 : ℝ) ^ 30 * η ≤ 1 / 2 := by
    have h1 : 5 * (10 : ℝ) ^ 30 * η ≤ 5 * (10 : ℝ) ^ 30 * ((10 : ℝ) ^ 90)⁻¹ :=
      mul_le_mul_of_nonneg_left hη_tiny (by positivity)
    have h2 : 5 * (10 : ℝ) ^ 30 * ((10 : ℝ) ^ 90)⁻¹ ≤ 1 / 2 := by norm_num
    exact h1.trans h2
  have hSg_ge_half : S / 2 ≤ S_g := by
    have h1 := (abs_le.mp (hSg_diff.trans hΔS_le)).1
    nlinarith
  have hSg_le_three_halves : S_g ≤ 3 * S / 2 := by
    have h1 := (abs_le.mp (hSg_diff.trans hΔS_le)).2
    nlinarith
  set A_f : ℝ := S ^ 2 / (8 * Real.pi)
  set A_g : ℝ := S_g ^ 2 / (8 * Real.pi)
  have hAf_quarter : (1 / 4 : ℝ) ≤ A_f := h3_A_ge_quarter hf.1 hf.2
  have hAg_quarter : (1 / 4 : ℝ) ≤ A_g := h3_A_ge_quarter hg_wf hQg_int
  have hAg_pos : 0 < A_g := by linarith
  have hAg_ge_quarter_Af : A_f / 4 ≤ A_g := by
    dsimp only [A_f, A_g]
    have hsq : (S / 2) ^ 2 ≤ S_g ^ 2 := pow_le_pow_left₀ (by positivity) hSg_ge_half 2
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hA_diff : |A_g - A_f| ≤ (15 * (10 : ℝ) ^ 30 * η) * A_f := by
    dsimp only [A_g, A_f]
    have hfac : S_g ^ 2 / (8 * Real.pi) - S ^ 2 / (8 * Real.pi) =
        (S_g - S) * (S_g + S) / (8 * Real.pi) := by ring
    rw [hfac, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi),
      abs_of_nonneg (add_nonneg hSg_nn hS_nn)]
    have hsum_le : S_g + S ≤ 3 * S := by linarith
    have hmul : |S_g - S| * (S_g + S) ≤ ((5 * (10 : ℝ) ^ 30 * η) * S) * (3 * S) :=
      mul_le_mul (hSg_diff.trans hΔS_le) hsum_le (add_nonneg hSg_nn hS_nn) (by positivity)
    calc
      |S_g - S| * (S_g + S) / (8 * Real.pi)
          ≤ ((5 * (10 : ℝ) ^ 30 * η) * S) * (3 * S) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right hmul (by positivity)
      _ = (15 * (10 : ℝ) ^ 30 * η) * (S ^ 2 / (8 * Real.pi)) := by ring
  set L_f : ℝ := ∫ x : PhaseSpace, |pureWigner f x|
  set L_g : ℝ := ∫ x : PhaseSpace, |pureWigner g x|
  have hQ0_int : Integrable (fun x : PhaseSpace => Real.sqrt (pureHusimi (fun _ : ℝ => (0 : ℂ)) x)) volume := by
    have h0 : (fun x : PhaseSpace => Real.sqrt (pureHusimi (fun _ : ℝ => (0 : ℂ)) x)) = fun _ => 0 := by
      ext x; simp [pureHusimi]
    rw [h0]; exact integrable_zero _ _ _
  have hW0 : ∀ x : PhaseSpace, pureWigner (fun _ : ℝ => (0 : ℂ)) x = 0 := fun x => by simp [pureWigner]
  have hLf_pair := wh_H1_lipschitz f (fun _ => 0) hf.1.1 (MemLp.zero) hf.2 hQ0_int
  have hLg_pair := wh_H1_lipschitz g (fun _ => 0) hg_mem (MemLp.zero) hQg_int hQ0_int
  have hLfg_pair := wh_H1_lipschitz f g hf.1.1 hg_mem hf.2 hQg_int
  have hLf_int : Integrable (fun x : PhaseSpace => |pureWigner f x|) volume := by
    simpa [hW0] using hLf_pair.1
  have hLg_int : Integrable (fun x : PhaseSpace => |pureWigner g x|) volume := by
    simpa [hW0] using hLg_pair.1
  have hLf_nn : 0 ≤ L_f := integral_nonneg fun _ => abs_nonneg _
  have hLf_le : L_f ≤ 2 * A_f := by
    have h1 := hLf_pair.2
    have hS0 : (∫ x : PhaseSpace, Real.sqrt (pureHusimi (fun _ : ℝ => (0 : ℂ)) x)) = 0 := by
      simp [pureHusimi]
    simp only [hW0, sub_zero, hS0, add_zero] at h1
    calc
      L_f ≤ S * S / (4 * Real.pi) := h1
      _ = 2 * A_f := by dsimp only [A_f]; ring
  have hL_diff : |L_f - L_g| ≤ (30 * (10 : ℝ) ^ 30 * η) * A_f := by
    have htri : |L_f - L_g| ≤ ∫ x : PhaseSpace, |pureWigner f x - pureWigner g x| := by
      have h1 : |L_f - L_g| = |∫ x : PhaseSpace, (|pureWigner f x| - |pureWigner g x|)| := by
        dsimp only [L_f, L_g]; rw [integral_sub hLf_int hLg_int]
      rw [h1]
      calc
        |∫ x : PhaseSpace, (|pureWigner f x| - |pureWigner g x|)|
            ≤ ∫ x : PhaseSpace, ‖|pureWigner f x| - |pureWigner g x|‖ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun x : PhaseSpace => |pureWigner f x| - |pureWigner g x|)
        _ ≤ ∫ x : PhaseSpace, |pureWigner f x - pureWigner g x| := by
              refine integral_mono (hLf_int.sub hLg_int).norm hLfg_pair.1 fun x => ?_
              rw [Real.norm_eq_abs]
              exact abs_abs_sub_abs_le_abs_sub _ _
    have hsum_le : S + S_g ≤ 3 * S := by linarith
    have hmul : Δ_S * (S + S_g) ≤ ((5 * (10 : ℝ) ^ 30 * η) * S) * (3 * S) :=
      mul_le_mul hΔS_le hsum_le (add_nonneg hS_nn hSg_nn) (by positivity)
    calc
      |L_f - L_g| ≤ Δ_S * (S + S_g) / (4 * Real.pi) := htri.trans hLfg_pair.2
      _ ≤ ((5 * (10 : ℝ) ^ 30 * η) * S) * (3 * S) / (4 * Real.pi) :=
            div_le_div_of_nonneg_right hmul (by positivity)
      _ = (30 * (10 : ℝ) ^ 30 * η) * A_f := by dsimp only [A_f]; ring
  have hL_ratio : |L_f / A_f - L_g / A_g| ≤ 9 * ((10 : ℝ) ^ 60 * η) := by
    have hfrac : L_f / A_f - L_g / A_g = (L_f * (A_g - A_f) + A_f * (L_f - L_g)) / (A_f * A_g) := by
      field_simp [hAf_pos.ne', hAg_pos.ne']; ring
    rw [hfrac, abs_div, abs_of_pos (mul_pos hAf_pos hAg_pos)]
    have hnum : |L_f * (A_g - A_f) + A_f * (L_f - L_g)| ≤
        (60 * (10 : ℝ) ^ 30 * η) * (A_f * A_f) := by
      calc
        |L_f * (A_g - A_f) + A_f * (L_f - L_g)|
            ≤ |L_f * (A_g - A_f)| + |A_f * (L_f - L_g)| := abs_add_le _ _
        _ = L_f * |A_g - A_f| + A_f * |L_f - L_g| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hLf_nn, abs_of_pos hAf_pos]
        _ ≤ (2 * A_f) * ((15 * (10 : ℝ) ^ 30 * η) * A_f) + A_f * ((30 * (10 : ℝ) ^ 30 * η) * A_f) :=
              add_le_add
                (mul_le_mul hLf_le hA_diff (abs_nonneg _) (by positivity))
                (mul_le_mul_of_nonneg_left hL_diff hAf_pos.le)
        _ = (60 * (10 : ℝ) ^ 30 * η) * (A_f * A_f) := by ring
    have hden : A_f * (A_f / 4) ≤ A_f * A_g := mul_le_mul_of_nonneg_left hAg_ge_quarter_Af hAf_pos.le
    calc
      |L_f * (A_g - A_f) + A_f * (L_f - L_g)| / (A_f * A_g)
          ≤ ((60 * (10 : ℝ) ^ 30 * η) * (A_f * A_f)) / (A_f * (A_f / 4)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 240 * (10 : ℝ) ^ 30 * η := by field_simp [hAf_pos.ne']; ring
      _ ≤ 9 * ((10 : ℝ) ^ 60 * η) := by nlinarith
  set D_f : ℝ := (max 0 (-(Real.pi * pureWigner f 0))) ^ 2
  set D_g : ℝ := (max 0 (-(Real.pi * pureWigner g 0))) ^ 2
  have hD_diff : |D_f - D_g| ≤ 8 * (10 : ℝ) ^ 30 * η := by
    set u : ℝ := max 0 (-(Real.pi * pureWigner f 0))
    set v : ℝ := max 0 (-(Real.pi * pureWigner g 0))
    have hu_nn : 0 ≤ u := le_max_left _ _
    have hv_nn : 0 ≤ v := le_max_left _ _
    have hu_le1 : u ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp (h3_pi_wigner_zero_abs_le_one hf.1)).1])
    have hv_le1 : v ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp (h3_pi_wigner_zero_abs_le_one hg_wf)).1])
    have huv_lip : |u - v| ≤ |Real.pi * pureWigner f 0 - Real.pi * pureWigner g 0| := by
      have h1 : |max 0 (-(Real.pi * pureWigner f 0)) - max 0 (-(Real.pi * pureWigner g 0))| ≤
          |(-(Real.pi * pureWigner f 0)) - (-(Real.pi * pureWigner g 0))| := by
        rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
        exact abs_max_sub_max_le_abs _ _ _
      have h2 : |(-(Real.pi * pureWigner f 0)) - (-(Real.pi * pureWigner g 0))| =
          |Real.pi * pureWigner f 0 - Real.pi * pureWigner g 0| := by
        rw [← abs_neg]; congr 1; ring
      exact h1.trans_eq h2
    have hD_eq : |D_f - D_g| = |u - v| * (u + v) := by
      dsimp only [D_f, D_g]
      have hfac : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg hu_nn hv_nn)]
    rw [hD_eq]
    have hpw := h3_pi_wigner_zero_diff_le hf.1 hg_wf
    calc
      |u - v| * (u + v) ≤ |Real.pi * pureWigner f 0 - Real.pi * pureWigner g 0| * 2 :=
        mul_le_mul huv_lip (by linarith) (add_nonneg hu_nn hv_nn) (abs_nonneg _)
      _ ≤ (2 * (2 * (10 : ℝ) ^ 30 * η)) * 2 := by nlinarith
      _ = 8 * (10 : ℝ) ^ 30 * η := by ring
  have hDf_le1 : D_f ≤ 1 := by
    have hu_nn : 0 ≤ max 0 (-(Real.pi * pureWigner f 0)) := le_max_left _ _
    have hu_le1 : max 0 (-(Real.pi * pureWigner f 0)) ≤ 1 :=
      max_le (by norm_num) (by linarith [(abs_le.mp (h3_pi_wigner_zero_abs_le_one hf.1)).1])
    dsimp only [D_f]
    nlinarith
  have hD_ratio : |D_f / A_f - D_g / A_g| ≤ 12 * ((10 : ℝ) ^ 60 * η) := by
    have hfrac : D_f / A_f - D_g / A_g = (D_f * (A_g - A_f) + A_f * (D_f - D_g)) / (A_f * A_g) := by
      field_simp [hAf_pos.ne', hAg_pos.ne']; ring
    rw [hfrac, abs_div, abs_of_pos (mul_pos hAf_pos hAg_pos)]
    have hDf_nn : 0 ≤ D_f := sq_nonneg _
    have hnum : |D_f * (A_g - A_f) + A_f * (D_f - D_g)| ≤ (23 * (10 : ℝ) ^ 30 * η) * A_f := by
      calc
        |D_f * (A_g - A_f) + A_f * (D_f - D_g)|
            ≤ |D_f * (A_g - A_f)| + |A_f * (D_f - D_g)| := abs_add_le _ _
        _ = D_f * |A_g - A_f| + A_f * |D_f - D_g| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hDf_nn, abs_of_pos hAf_pos]
        _ ≤ 1 * ((15 * (10 : ℝ) ^ 30 * η) * A_f) + A_f * (8 * (10 : ℝ) ^ 30 * η) :=
              add_le_add
                (mul_le_mul hDf_le1 hA_diff (abs_nonneg _) (by norm_num))
                (mul_le_mul_of_nonneg_left hD_diff hAf_pos.le)
        _ = (23 * (10 : ℝ) ^ 30 * η) * A_f := by ring
    have hden : A_f * (1 / 4 : ℝ) ≤ A_f * A_g := mul_le_mul_of_nonneg_left hAg_quarter hAf_pos.le
    calc
      |D_f * (A_g - A_f) + A_f * (D_f - D_g)| / (A_f * A_g)
          ≤ ((23 * (10 : ℝ) ^ 30 * η) * A_f) / (A_f * (1 / 4 : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 92 * (10 : ℝ) ^ 30 * η := by field_simp [hAf_pos.ne']; ring
      _ ≤ 12 * ((10 : ℝ) ^ 60 * η) := by nlinarith
  exact ⟨hAg_pos, hL_ratio, hD_ratio⟩

theorem OMA.solution :
    OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1_H3_R1.H3]
  intro f hf hAf_pos hYint hYle n hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set S : ℝ := ∫ x : PhaseSpace, Real.sqrt (pureHusimi f x)
  have hS_nn : 0 ≤ S := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hBf : Integrable (d_B f) volume := d_integrable_B_of_sqrt_pureHusimi hf.1.1 hf.2
  set M_B : ℝ := ∫ x : PhaseSpace, ‖d_B f x‖
  have hMB_eq : M_B = Real.sqrt (2 * Real.pi) * S := by
    have hpt : (fun x : PhaseSpace => ‖d_B f x‖) =
        fun x : PhaseSpace => Real.sqrt (2 * Real.pi) * Real.sqrt (pureHusimi f x) := by
      ext x; rw [d_sqrt_pureHusimi_eq, mul_div_cancel₀ _ hsqrt2pi_pos.ne']
    rw [show M_B = ∫ x : PhaseSpace, ‖d_B f x‖ from rfl, hpt, integral_const_mul]
  have hS_le : S ≤ (10 : ℝ) ^ 27 := h3_S_upper_bound hf.1 hf.2 hYint hYle
  have hMB_le : M_B ≤ (10 : ℝ) ^ 28 := by
    have hrt : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    rw [hMB_eq]
    nlinarith
  set η : ℝ := Real.exp (-Real.sqrt (n : ℝ) / 1024000000)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_tiny : η ≤ ((10 : ℝ) ^ 90)⁻¹ := h3_eta_le_inv_pow90 hn
  obtain ⟨α, hφ0_mem, hBφ0_int, hBdiff_le⟩ := h3_unnorm_approx hf hYint hYle hn
  let φ0 : Wavefunction := fun t =>
    ∑ k ∈ Finset.range (n + 1), α k * (d_hermite k t * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ))
  have hBdiff_int : Integrable (d_B (fun t => f t - φ0 t)) volume := by
    have heq : d_B (fun t => f t - φ0 t) = fun xp => d_B f xp - d_B φ0 xp := by
      ext xp; exact d_B_sub hf.1.1 hφ0_mem xp
    rw [heq]; exact hBf.sub hBφ0_int
  set N0 : ℝ := Real.sqrt (∫ t : ℝ, Complex.normSq (φ0 t))
  set e0 : ℝ := Real.sqrt (∫ t : ℝ, Complex.normSq (f t - φ0 t))
  have he0_le : e0 ≤ (10 : ℝ) ^ 30 * η := by
    have hl2 := d_l2_norm_le_of_B_integrable (hf.1.1.sub hφ0_mem) hBdiff_int
    have hnum : (∫ xp : PhaseSpace, ‖d_B (fun t => f t - φ0 t) xp‖) / (2 * Real.pi) ≤ (10 : ℝ) ^ 30 * η := by
      have h2pi_gt : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 20 * η * M_B ≤ 20 * η * (10 : ℝ) ^ 28 :=
        mul_le_mul_of_nonneg_left hMB_le (by positivity)
      nlinarith
    have hsq : (∫ xp : PhaseSpace, ‖d_B (fun t => f t - φ0 t) xp‖) ^ 2 / (2 * Real.pi) ^ 2 ≤
        ((10 : ℝ) ^ 30 * η) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hnum 2
    calc
      e0 ≤ Real.sqrt (((10 : ℝ) ^ 30 * η) ^ 2) := Real.sqrt_le_sqrt (hl2.trans hsq)
      _ = (10 : ℝ) ^ 30 * η := Real.sqrt_sq (by positivity)
  have hN0_diff : |N0 - 1| ≤ e0 := by
    have h1 : 1 ≤ N0 + e0 := by
      have htri := h3_l2_tri φ0 (fun t => f t - φ0 t) hφ0_mem (hf.1.1.sub hφ0_mem)
      have heq : (fun t : ℝ => Complex.normSq (φ0 t + (f t - φ0 t))) = fun t => Complex.normSq (f t) := by
        ext t; congr 1; ring
      rw [heq, hf.1.2, Real.sqrt_one] at htri
      exact htri
    have h2 : N0 ≤ 1 + e0 := by
      have htri := h3_l2_tri f (fun t => -(f t - φ0 t)) hf.1.1 (hf.1.1.sub hφ0_mem).neg
      have heq : (fun t : ℝ => Complex.normSq (f t + -(f t - φ0 t))) = fun t => Complex.normSq (φ0 t) := by
        ext t; congr 1; ring
      have hneg : (fun t : ℝ => Complex.normSq (-(f t - φ0 t))) = fun t => Complex.normSq (f t - φ0 t) := by
        ext t; exact Complex.normSq_neg _
      rw [heq, hf.1.2, Real.sqrt_one, hneg] at htri
      exact htri
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h10_30_eta : (10 : ℝ) ^ 30 * η ≤ 1 / 4 := by
    have h1 : (10 : ℝ) ^ 30 * η ≤ (10 : ℝ) ^ 30 * ((10 : ℝ) ^ 90)⁻¹ :=
      mul_le_mul_of_nonneg_left hη_tiny (by positivity)
    have h2 : (10 : ℝ) ^ 30 * ((10 : ℝ) ^ 90)⁻¹ ≤ 1 / 4 := by norm_num
    exact h1.trans h2
  have hN0_ge_half : (1 / 2 : ℝ) ≤ N0 := by
    have h1 := (abs_le.mp (hN0_diff.trans he0_le)).1
    linarith
  have hN0_pos : 0 < N0 := by linarith
  let g : Wavefunction := fun t => ((N0⁻¹ : ℝ) : ℂ) * φ0 t
  have hg_mem : MemLp g 2 volume := hφ0_mem.const_mul _
  have hg_norm : (∫ t : ℝ, Complex.normSq (g t)) = 1 := by
    have hpt : (fun t : ℝ => Complex.normSq (g t)) = fun t => (N0 ^ 2)⁻¹ * Complex.normSq (φ0 t) := by
      ext t; dsimp only [g]; rw [map_mul, Complex.normSq_ofReal, ← sq, inv_pow]
    rw [hpt, integral_const_mul]
    have hN0_sq : N0 ^ 2 = ∫ t : ℝ, Complex.normSq (φ0 t) :=
      Real.sq_sqrt (integral_nonneg fun _ => Complex.normSq_nonneg _)
    rw [← hN0_sq, inv_mul_cancel₀ (pow_ne_zero 2 hN0_pos.ne')]
  have hg_wf : IsWavefunction g := ⟨hg_mem, hg_norm⟩
  have hg_poly : ∃ a : ℕ → ℂ, ∀ t : ℝ, g t =
      (∑ k ∈ Finset.range (n + 1), a k * (t : ℂ) ^ k) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ) := by
    rcases h3_hermite_lincomb_poly n (fun k => ((N0⁻¹ : ℝ) : ℂ) * α k) with ⟨a, ha⟩
    refine ⟨a, fun t => ?_⟩
    rw [← ha t]
    dsimp only [g, φ0]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hBg_int : Integrable (d_B g) volume := by
    have heq : d_B g = fun xp => ((N0⁻¹ : ℝ) : ℂ) * d_B φ0 xp := by ext xp; exact d_B_const_mul _ _ xp
    rw [heq]; exact hBφ0_int.const_mul _
  have hQg_int : Integrable (fun x : PhaseSpace => Real.sqrt (pureHusimi g x)) volume :=
    d_integrable_sqrt_pureHusimi_of_B hBg_int
  have hBφ0_norm_le : (∫ xp : PhaseSpace, ‖d_B φ0 xp‖) ≤ M_B + 20 * η * M_B := by
    have h1 : (∫ xp : PhaseSpace, ‖d_B φ0 xp‖) ≤
        ∫ xp : PhaseSpace, (‖d_B f xp‖ + ‖d_B (fun t => f t - φ0 t) xp‖) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hBf.norm.add hBdiff_int.norm) (Eventually.of_forall fun xp => ?_)
      dsimp only
      rw [d_B_sub hf.1.1 hφ0_mem xp]
      have hsub : d_B φ0 xp = d_B f xp - (d_B f xp - d_B φ0 xp) := by ring
      calc
        ‖d_B φ0 xp‖ = ‖d_B f xp - (d_B f xp - d_B φ0 xp)‖ := by rw [← hsub]
        _ ≤ ‖d_B f xp‖ + ‖d_B f xp - d_B φ0 xp‖ := norm_sub_le _ _
    rw [integral_add hBf.norm hBdiff_int.norm] at h1
    linarith
  have hcoeff_inv : |1 - N0⁻¹| ≤ 2 * (10 : ℝ) ^ 30 * η := by
    have h1 : 1 - N0⁻¹ = (N0 - 1) / N0 := by field_simp [hN0_pos.ne']
    rw [h1, abs_div, abs_of_pos hN0_pos]
    calc
      |N0 - 1| / N0 ≤ ((10 : ℝ) ^ 30 * η) / (1 / 2) :=
        div_le_div₀ (by positivity) (hN0_diff.trans he0_le) (by norm_num) hN0_ge_half
      _ = 2 * (10 : ℝ) ^ 30 * η := by ring
  have hB_0g_int : Integrable (d_B (fun t => φ0 t - g t)) volume := by
    have heq : d_B (fun t => φ0 t - g t) = fun xp => d_B φ0 xp - d_B g xp := by
      ext xp; exact d_B_sub hφ0_mem hg_mem xp
    rw [heq]; exact hBφ0_int.sub hBg_int
  have hB_0g_le : (∫ xp : PhaseSpace, ‖d_B (fun t => φ0 t - g t) xp‖) ≤
      (4 * (10 : ℝ) ^ 30 * η) * M_B := by
    have heq : (fun xp : PhaseSpace => ‖d_B (fun t => φ0 t - g t) xp‖) =
        fun xp => |1 - N0⁻¹| * ‖d_B φ0 xp‖ := by
      ext xp
      rw [d_B_sub hφ0_mem hg_mem xp, show d_B g xp = ((N0⁻¹ : ℝ) : ℂ) * d_B φ0 xp from d_B_const_mul _ _ xp]
      have hfac : d_B φ0 xp - ((N0⁻¹ : ℝ) : ℂ) * d_B φ0 xp = ((1 - N0⁻¹ : ℝ) : ℂ) * d_B φ0 xp := by
        push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [heq, integral_const_mul]
    have h20eta : 20 * η ≤ 1 := by
      have h1 : 20 * η ≤ 20 * ((10 : ℝ) ^ 90)⁻¹ := mul_le_mul_of_nonneg_left hη_tiny (by norm_num)
      have h2 : (20 : ℝ) * ((10 : ℝ) ^ 90)⁻¹ ≤ 1 := by norm_num
      exact h1.trans h2
    have hMB_nn : 0 ≤ M_B := integral_nonneg fun _ => norm_nonneg _
    have hBφ0_le2 : (∫ xp : PhaseSpace, ‖d_B φ0 xp‖) ≤ 2 * M_B := by nlinarith
    calc
      |1 - N0⁻¹| * (∫ xp : PhaseSpace, ‖d_B φ0 xp‖)
          ≤ (2 * (10 : ℝ) ^ 30 * η) * (2 * M_B) :=
            mul_le_mul hcoeff_inv hBφ0_le2 (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      _ = (4 * (10 : ℝ) ^ 30 * η) * M_B := by ring
  have hΔS_le : (∫ x : PhaseSpace, Real.sqrt (pureHusimi (fun t => f t - g t) x)) ≤
      (5 * (10 : ℝ) ^ 30 * η) * S := by
    have hB_fg_le : (∫ xp : PhaseSpace, ‖d_B (fun t => f t - g t) xp‖) ≤
        (5 * (10 : ℝ) ^ 30 * η) * M_B := by
      have h1 : (∫ xp : PhaseSpace, ‖d_B (fun t => f t - g t) xp‖) ≤
          ∫ xp : PhaseSpace, (‖d_B (fun t => f t - φ0 t) xp‖ + ‖d_B (fun t => φ0 t - g t) xp‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hBdiff_int.norm.add hB_0g_int.norm) (Eventually.of_forall fun xp => ?_)
        dsimp only
        rw [d_B_sub hf.1.1 hg_mem xp, d_B_sub hf.1.1 hφ0_mem xp, d_B_sub hφ0_mem hg_mem xp]
        exact norm_sub_le_norm_sub_add_norm_sub (d_B f xp) (d_B φ0 xp) (d_B g xp)
      rw [integral_add hBdiff_int.norm hB_0g_int.norm] at h1
      have hMB_nn : 0 ≤ M_B := integral_nonneg fun _ => norm_nonneg _
      nlinarith
    have hΔS_eq : (∫ x : PhaseSpace, Real.sqrt (pureHusimi (fun t => f t - g t) x)) =
        (∫ xp : PhaseSpace, ‖d_B (fun t => f t - g t) xp‖) / Real.sqrt (2 * Real.pi) := by
      simp_rw [d_sqrt_pureHusimi_eq]
      exact integral_div _ _
    rw [hΔS_eq, div_le_iff₀ hsqrt2pi_pos]
    rw [hMB_eq] at hB_fg_le
    linarith
  have hfg_l2 : Real.sqrt (∫ t : ℝ, Complex.normSq (f t - g t)) ≤ 2 * (10 : ℝ) ^ 30 * η := by
    have htri := h3_l2_tri (fun t => f t - φ0 t) (fun t => φ0 t - g t)
      (hf.1.1.sub hφ0_mem) (hφ0_mem.sub hg_mem)
    have hadd : (fun t : ℝ => Complex.normSq ((f t - φ0 t) + (φ0 t - g t))) =
        fun t => Complex.normSq (f t - g t) := by ext t; congr 1; ring
    rw [hadd] at htri
    have h0g_l2 : Real.sqrt (∫ t : ℝ, Complex.normSq (φ0 t - g t)) = |N0 - 1| := by
      have hpt : (fun t : ℝ => Complex.normSq (φ0 t - g t)) =
          fun t => (1 - N0⁻¹) ^ 2 * Complex.normSq (φ0 t) := by
        ext t
        dsimp only [g]
        have hfac : φ0 t - ((N0⁻¹ : ℝ) : ℂ) * φ0 t = ((1 - N0⁻¹ : ℝ) : ℂ) * φ0 t := by push_cast; ring
        rw [hfac, map_mul, Complex.normSq_ofReal, ← sq]
      rw [hpt, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      have h1 : |1 - N0⁻¹| * N0 = |N0 - 1| := by
        rw [← abs_of_pos hN0_pos, ← abs_mul]
        congr 1
        rw [abs_of_pos hN0_pos]
        field_simp [hN0_pos.ne']
      exact h1
    rw [h0g_l2] at htri
    linarith [hN0_diff, he0_le]
  rcases h3_ratio_bounds hf hg_wf hQg_int hAf_pos hη_pos hη_tiny hΔS_le hfg_l2 with ⟨hAg_pos, hL_ratio, hD_ratio⟩
  exact ⟨g, hg_wf, hg_poly, hAg_pos, hL_ratio, hD_ratio⟩

end WH_H3_QuantitativeApprox
