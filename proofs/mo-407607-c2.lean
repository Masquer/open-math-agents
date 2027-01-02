import OMAStatements.S_mo_407607_c2
import Mathlib

namespace HypPDE

open Filter Topology OMA.S_mo_407607_c2

/-- a primitive of a real analytic function is real analytic -/
lemma prim_analytic {G H : ℝ → ℝ} {x : ℝ} (hG : AnalyticAt ℝ G x) (hH : ∀ y, HasDerivAt H (G y) y) :
    AnalyticAt ℝ H x := by
  obtain ⟨p, r, hp⟩ := hG
  set q : FormalMultilinearSeries ℝ ℝ ℝ := .ofScalars ℝ (fun n => p.coeff (n - 1) / n) with hq
  have hqc : ∀ n, q.coeff n = p.coeff (n - 1) / n := fun n => by rw [hq, FormalMultilinearSeries.coeff_ofScalars]
  have hrad : 0 < q.radius := by
    obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hp.r_pos.trans_le hp.r_le)
    obtain ⟨C, hC, hb⟩ := p.norm_mul_pow_le_of_lt_radius hs
    refine hs0.trans_le (q.le_radius_of_bound (C * s) fun n => ?_)
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, hqc]
    rcases n with _ | n
    · simp; positivity
    · have h1 := hb n
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef] at h1
      have h2 : ‖p.coeff (n + 1 - 1) / ((n + 1 : ℕ) : ℝ)‖ ≤ ‖p.coeff n‖ := by
        rw [norm_div, Nat.add_sub_cancel]
        refine div_le_self (norm_nonneg _) ?_
        rw [Real.norm_of_nonneg (by positivity)]; push_cast; linarith [n.cast_nonneg (α := ℝ)]
      calc _ ≤ ‖p.coeff n‖ * (s : ℝ) ^ (n + 1) := by gcongr
        _ = ‖p.coeff n‖ * (s : ℝ) ^ n * s := by ring
        _ ≤ C * s := by gcongr
  have hqs := q.hasFPowerSeriesOnBall hrad
  have e1 := hqs.fderiv.eventually_hasSum_sub
  have e2 : ∀ᶠ y in 𝓝 (0 : ℝ), HasSum (fun n => y ^ n • p.coeff n) (G (x + y)) :=
    hasFPowerSeriesAt_iff.1 ⟨r, hp⟩
  have e3 : ∀ᶠ y in 𝓝 (0 : ℝ), AnalyticAt ℝ q.sum y := hqs.analyticAt.eventually_analyticAt
  have e4 : ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt (fun z => H (x + z) - q.sum z) 0 y := by
    filter_upwards [e1, e2, e3] with y h1 h2 h3
    have h5 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum h1
    have h6 : ∀ n, (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (q.derivSeries n fun _ => y - 0) = y ^ n • p.coeff n := by
      intro n
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, sub_zero, map_smul, ContinuousLinearMap.apply_apply,
        FormalMultilinearSeries.derivSeries_coeff_one, hqc]
      congr 1
      have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, nsmul_eq_mul]; field_simp
    have h7 : fderiv ℝ q.sum y 1 = G (x + y) := by
      refine HasSum.unique (f := fun n => y ^ n • p.coeff n) ?_ h2
      have := h5.congr_fun (fun n => (h6 n).symm)
      exact this
    have h8 : HasDerivAt q.sum (G (x + y)) y := by
      rw [← h7]; exact h3.differentiableAt.hasFDerivAt.hasDerivAt
    have h9 : HasDerivAt (fun z => H (x + z)) (G (x + y)) y := (hH (x + y)).comp_const_add x y
    exact (h9.sub h8).congr_deriv (sub_self _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 e4
  have hconst : ∀ z ∈ Metric.ball (0 : ℝ) ε, H (x + z) = q.sum z + (H x - q.sum 0) := by
    intro z hz
    have := (convex_ball (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun y hy => (hball y hy).hasDerivWithinAt) (by simp) (Metric.mem_ball_self hε) hz
    simp only [zero_mul, add_zero, norm_le_zero_iff] at this
    linarith
  have h0 : AnalyticAt ℝ (fun y => q.sum (y - x) + (H x - q.sum 0)) x := by
    refine AnalyticAt.add ?_ analyticAt_const
    refine AnalyticAt.fun_comp (g := q.sum) ?_ (analyticAt_id.sub analyticAt_const)
    simpa using hqs.analyticAt
  refine h0.congr ?_
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have := hconst (y - x) (by simpa [Real.dist_eq] using hy)
  rw [← this]; congr 1; ring

/-- the equation for `w + e^(at/2 - B/2) (Φ(x+t) + Ψ(x-t))` -/
lemma core (a : ℝ) {b B c d w P P' P'' Q Q' Q'' : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hB : ∀ x, HasDerivAt B (b x) x)
    (hc : ∀ x, c x = deriv b x / 2 + b x ^ 2 / 4 - a ^ 2 / 4) (hw : ContDiff ℝ 2 w)
    (hwd : ∀ x, deriv (deriv w) x + b x * deriv w x + c x * w x + d x = 0)
    (hP : ∀ y, HasDerivAt P (P' y) y) (hP' : ∀ y, HasDerivAt P' (P'' y) y)
    (hQ : ∀ y, HasDerivAt Q (Q' y) y) (hQ' : ∀ y, HasDerivAt Q' (Q'' y) y)
    (u : ℝ → ℝ → ℝ) (hu : ∀ x t, u x t = w x + Real.exp (a * t / 2 - B x / 2) * (P (x + t) + Q (x - t))) :
    (∀ x t, deriv (fun s => u x s) t = Real.exp (a * t / 2 - B x / 2) *
      (P' (x + t) - Q' (x - t) + a / 2 * (P (x + t) + Q (x - t)))) ∧
    ∀ x t, deriv (deriv fun s => u x s) t - a * deriv (fun s => u x s) t =
      deriv (deriv fun y => u y t) x + b x * deriv (fun y => u y t) x + c x * u x t + d x := by
  have tp : ∀ {R R' : ℝ → ℝ}, (∀ y, HasDerivAt R (R' y) y) → ∀ x t, HasDerivAt (fun s => R (x + s)) (R' (x + t)) t :=
    fun h x t => (h _).comp_const_add x t
  have tm : ∀ {R R' : ℝ → ℝ}, (∀ y, HasDerivAt R (R' y) y) → ∀ x t, HasDerivAt (fun s => R (x - s)) (-R' (x - t)) t :=
    fun h x t => (h _).comp_const_sub x t
  have xp : ∀ {R R' : ℝ → ℝ}, (∀ y, HasDerivAt R (R' y) y) → ∀ x t, HasDerivAt (fun y => R (y + t)) (R' (x + t)) x :=
    fun h x t => (h _).comp_add_const x t
  have xm : ∀ {R R' : ℝ → ℝ}, (∀ y, HasDerivAt R (R' y) y) → ∀ x t, HasDerivAt (fun y => R (y - t)) (R' (x - t)) x :=
    fun h x t => (h _).comp_sub_const x t
  have Et : ∀ x t, HasDerivAt (fun s => Real.exp (a * s / 2 - B x / 2)) (Real.exp (a * t / 2 - B x / 2) * (a / 2)) t := by
    intro x t
    have : HasDerivAt (fun s => a * s / 2 - B x / 2) (a / 2) t := by
      simpa using (((hasDerivAt_id t).const_mul a).div_const 2).sub_const (B x / 2)
    exact this.exp
  have Ex : ∀ x t, HasDerivAt (fun y => Real.exp (a * t / 2 - B y / 2)) (Real.exp (a * t / 2 - B x / 2) * (-(b x / 2))) x := by
    intro x t
    exact (((hB x).div_const 2).const_sub (a * t / 2)).exp
  have hwd1 : ∀ x, HasDerivAt w (deriv w x) x := fun x => (hw.differentiable (by norm_num) x).hasDerivAt
  have hwd2 : ∀ x, HasDerivAt (deriv w) (deriv (deriv w) x) x := fun x =>
    ((hw.iterate_deriv' 1 1).differentiable (by norm_num) x).hasDerivAt
  have hbd : ∀ x, HasDerivAt b (deriv b x) x := fun x => (hb.differentiable (by norm_num) x).hasDerivAt
  have ut : ∀ x t, HasDerivAt (fun s => u x s) (Real.exp (a * t / 2 - B x / 2) *
      (P' (x + t) - Q' (x - t) + a / 2 * (P (x + t) + Q (x - t)))) t := by
    intro x t
    simp_rw [hu]
    refine (((Et x t).mul ((tp hP x t).add (tm hQ x t))).const_add (w x)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have utt : ∀ x t, HasDerivAt (fun t => Real.exp (a * t / 2 - B x / 2) *
      (P' (x + t) - Q' (x - t) + a / 2 * (P (x + t) + Q (x - t)))) (Real.exp (a * t / 2 - B x / 2) *
      (P'' (x + t) + Q'' (x - t) + a * (P' (x + t) - Q' (x - t)) + a ^ 2 / 4 * (P (x + t) + Q (x - t)))) t := by
    intro x t
    refine ((Et x t).mul (((tp hP' x t).sub (tm hQ' x t)).add
      (((tp hP x t).add (tm hQ x t)).const_mul (a / 2)))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have ux : ∀ x t, HasDerivAt (fun y => u y t) (deriv w x + Real.exp (a * t / 2 - B x / 2) *
      (P' (x + t) + Q' (x - t) - b x / 2 * (P (x + t) + Q (x - t)))) x := by
    intro x t
    simp_rw [hu]
    refine ((hwd1 x).add ((Ex x t).mul ((xp hP x t).add (xm hQ x t)))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have uxx : ∀ x t, HasDerivAt (fun x => deriv w x + Real.exp (a * t / 2 - B x / 2) *
      (P' (x + t) + Q' (x - t) - b x / 2 * (P (x + t) + Q (x - t)))) (deriv (deriv w) x + Real.exp (a * t / 2 - B x / 2) *
      (P'' (x + t) + Q'' (x - t) - b x * (P' (x + t) + Q' (x - t))
        + (b x ^ 2 / 4 - deriv b x / 2) * (P (x + t) + Q (x - t)))) x := by
    intro x t
    refine ((hwd2 x).add ((Ex x t).mul (((xp hP' x t).add (xm hQ' x t)).sub
      (((hbd x).div_const 2).mul ((xp hP x t).add (xm hQ x t)))))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  refine ⟨fun x t => (ut x t).deriv, fun x t => ?_⟩
  have e1 : (deriv fun s => u x s) = _ := funext fun t => (ut x t).deriv
  have e2 : (deriv fun y => u y t) = _ := funext fun x => (ux x t).deriv
  rw [e1, e2, (utt x t).deriv, (uxx x t).deriv, hu]
  have := hwd x
  rw [hc] at this ⊢
  linear_combination -this

end HypPDE

open HypPDE in
theorem OMA.solution : type_of% @OMA.S_mo_407607_c2.main := by
  intro a b B c d f g w hb hB hc hf hg hw hwd
  have hB2 : ContDiff ℝ 2 B := by
    have hd : deriv B = b := funext fun x => (hB x).deriv
    exact (contDiff_succ_iff_deriv (n := 1)).2 ⟨fun x => (hB x).differentiableAt, by simp, by rw [hd]; exact hb⟩
  have hF : ContDiff ℝ 2 (OMA.S_mo_407607_c2.F B f w) :=
    (Real.contDiff_exp.comp (hB2.div_const 2)).mul (hf.sub hw)
  have hG : ContDiff ℝ 1 (OMA.S_mo_407607_c2.G a B f g w) :=
    (Real.contDiff_exp.comp ((hB2.of_le (by norm_num)).div_const 2)).mul
      (hg.sub (contDiff_const.mul ((hf.sub hw).of_le (by norm_num))))
  set F := OMA.S_mo_407607_c2.F B f w with hFd
  set G := OMA.S_mo_407607_c2.G a B f g w with hGd
  set H : ℝ → ℝ := fun y => ∫ s in (0:ℝ)..y, G s with hHd
  have hH : ∀ y, HasDerivAt H (G y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hG.continuous.intervalIntegrable _ _)
      (hG.continuous.stronglyMeasurableAtFilter _ _) hG.continuous.continuousAt
  have hH2 : ContDiff ℝ 2 H := by
    have hd : deriv H = G := funext fun x => (hH x).deriv
    exact (contDiff_succ_iff_deriv (n := 1)).2 ⟨fun x => (hH x).differentiableAt, by simp, by rw [hd]; exact hG⟩
  have hint : ∀ x t, ∫ y in (x - t)..(x + t), G y = H (x + t) - H (x - t) := fun x t =>
    (intervalIntegral.integral_interval_sub_left (hG.continuous.intervalIntegrable _ _)
      (hG.continuous.intervalIntegrable _ _)).symm
  have hF1 : ∀ y, HasDerivAt F (deriv F y) y := fun x => (hF.differentiable (by norm_num) x).hasDerivAt
  have hF2 : ∀ y, HasDerivAt (deriv F) (deriv (deriv F) y) y := fun x =>
    ((hF.iterate_deriv' 1 1).differentiable (by norm_num) x).hasDerivAt
  have hG1 : ∀ y, HasDerivAt G (deriv G y) y := fun x => (hG.differentiable (by norm_num) x).hasDerivAt
  have hsol : ∀ x t, OMA.S_mo_407607_c2.sol a B f g w x t = w x + Real.exp (a * t / 2 - B x / 2) *
      ((fun y => (F y + H y) / 2) (x + t) + (fun y => (F y - H y) / 2) (x - t)) := by
    intro x t
    unfold OMA.S_mo_407607_c2.sol
    rw [← hFd, ← hGd, hint]; ring
  obtain ⟨h1, h2⟩ := core a (P := fun y => (F y + H y) / 2) (Q := fun y => (F y - H y) / 2) hb hB hc hw hwd
    (fun y => ((hF1 y).add (hH y)).div_const 2) (fun y => ((hF2 y).add (hG1 y)).div_const 2)
    (fun y => ((hF1 y).sub (hH y)).div_const 2) (fun y => ((hF2 y).sub (hG1 y)).div_const 2)
    (OMA.S_mo_407607_c2.sol a B f g w) hsol
  have hE : ∀ x, Real.exp (-(B x / 2)) * Real.exp (B x / 2) = 1 := fun x => by rw [← Real.exp_add]; simp
  refine ⟨?_, h2, fun x => ⟨?_, ?_⟩, ?_⟩
  · simp_rw [hsol]
    fun_prop
  · rw [hsol]
    simp only [mul_zero, zero_div, zero_sub, add_zero, sub_zero]
    rw [hFd]; unfold OMA.S_mo_407607_c2.F
    linear_combination (f x - w x) * hE x
  · rw [h1]
    simp only [mul_zero, zero_div, zero_sub, add_zero, sub_zero]
    have : F x = Real.exp (B x / 2) * (f x - w x) := rfl
    have h' : G x = Real.exp (B x / 2) * (g x - a / 2 * (f x - w x)) := rfl
    rw [this, h']
    linear_combination g x * hE x
  · intro han x t
    have hBa : ∀ y, AnalyticAt ℝ B y := fun y => prim_analytic (han y).1 hB
    have hEa : ∀ y, AnalyticAt ℝ (fun y => Real.exp (B y / 2)) y := fun y => (hBa y).div_const.rexp
    have hFa : ∀ y, AnalyticAt ℝ F y := fun y => (hEa y).mul ((han y).2.1.sub (han y).2.2.2)
    have hGa : ∀ y, AnalyticAt ℝ G y := fun y =>
      (hEa y).mul ((han y).2.2.1.sub (analyticAt_const.mul ((han y).2.1.sub (han y).2.2.2)))
    have hHa : ∀ y, AnalyticAt ℝ H y := fun y => prim_analytic (hGa y) hH
    simp_rw [hsol]
    have l1 : AnalyticAt ℝ (fun s : ℝ => x + s) t := analyticAt_const.add analyticAt_id
    have l2 : AnalyticAt ℝ (fun s : ℝ => x - s) t := analyticAt_const.sub analyticAt_id
    have l3 : AnalyticAt ℝ (fun s : ℝ => Real.exp (a * s / 2 - B x / 2)) t :=
      (((analyticAt_const.mul analyticAt_id).div_const).sub analyticAt_const).rexp
    refine analyticAt_const.add (l3.mul (AnalyticAt.add ?_ ?_))
    · exact (((hFa _).fun_comp l1).add ((hHa _).fun_comp l1)).div_const
    · exact (((hFa _).fun_comp l2).sub ((hHa _).fun_comp l2)).div_const
