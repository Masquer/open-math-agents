import OMAStatements.S_mo_400787_c2
import Mathlib

namespace C2_400787
open MeasureTheory Set Filter Topology OMA.S_mo_400787_c2
open scoped ContDiff

/-- two locally finite measures with the same smooth test integrals are equal -/
lemma eq_of_test (μ ν : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, g x ∂μ = ∫ x, g x ∂ν) :
    μ = ν := by
  set ρ := μ + ν with hρ
  have hρf : IsLocallyFiniteMeasure ρ := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, h1⟩ := μ.finiteAt_nhds x
    obtain ⟨V, hV, h2⟩ := ν.finiteAt_nhds x
    refine ⟨U ∩ V, Filter.inter_mem hU hV, ?_⟩
    rw [hρ, Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt h1,
      (measure_mono inter_subset_right).trans_lt h2⟩
  have l1 : μ ≤ ρ := Measure.le_add_right le_rfl
  have l2 : ν ≤ ρ := Measure.le_add_left le_rfl
  have a1 : μ ≪ ρ := l1.absolutelyContinuous
  have a2 : ν ≪ ρ := l2.absolutelyContinuous
  have bd : ∀ (m : Measure ℝ), m ≤ ρ → LocallyIntegrable (fun x => (m.rnDeriv ρ x).toReal) ρ := by
    intro m hm
    have : SigmaFinite m := by
      have : IsLocallyFiniteMeasure m := Measure.isLocallyFiniteMeasure_of_le hm
      infer_instance
    refine (locallyIntegrable_const (1 : ℝ)).mono
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [Measure.rnDeriv_le_one_of_le hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, norm_one]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
  have key := ae_eq_of_integral_contDiff_smul_eq (bd μ l1) (bd ν l2) (fun g hg hc => by
    have e : ∀ (m : Measure ℝ), m ≤ ρ → ∫ x, g x • (m.rnDeriv ρ x).toReal ∂ρ = ∫ x, g x ∂m := by
      intro m hm
      have : SigmaFinite m := by
        have : IsLocallyFiniteMeasure m := Measure.isLocallyFiniteMeasure_of_le hm
        infer_instance
      rw [← integral_rnDeriv_smul hm.absolutelyContinuous]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [mul_comm]
    rw [e μ l1, e ν l2, h g hg hc])
  rw [← Measure.withDensity_rnDeriv_eq μ ρ a1, ← Measure.withDensity_rnDeriv_eq ν ρ a2]
  refine withDensity_congr_ae ?_
  filter_upwards [key, Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ] with x hx h1 h2
  exact (ENNReal.toReal_eq_toReal_iff' h1.ne h2.ne).mp hx

/-- a smooth compactly supported function of integral zero has a smooth compactly supported
primitive -/
lemma prim (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (h0 : ∫ x, g x = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ ∀ x, HasDerivAt G (g x) x := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hz : ∀ x, R < |x| → g x = 0 := by
    intro x hx
    by_contra h
    have := hR (subset_tsupport g (Function.mem_support.mpr h))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  have gc := hg.continuous
  have hd : ∀ x, HasDerivAt (fun x => ∫ y in (-(R + 1))..x, g y) (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _)
      (gc.stronglyMeasurableAtFilter _ _) gc.continuousAt
  refine ⟨_, ?_, ?_, hd⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [funext fun x => (hd x).deriv]
    exact hg
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun x hx => ?_
    rcases lt_or_ge x (-(R + 1)) with h | h
    · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun y hy => ?_)]
      · simp
      · rw [uIcc_of_ge h.le] at hy
        apply hz
        rw [lt_abs]; right; linarith [hy.2]
    · have hx2 : R + 1 < x := by
        by_contra h'
        exact hx ⟨h, not_lt.mp h'⟩
      rw [intervalIntegral.integral_eq_integral_of_support_subset, h0]
      intro y hy
      by_contra h'
      apply hy
      apply hz
      rw [lt_abs]
      rw [mem_Ioc, not_and_or, not_lt, not_le] at h'
      rcases h' with h' | h'
      · right; linarith
      · left; linarith

/-- smooth compactly supported functions -/
def E : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ HasCompactSupport g}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun _ _ hx => ⟨contDiff_const.smul hx.1, hx.2.smul_left⟩

lemma E_int (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (w : ℝ → ℝ) (hw : Continuous w) (g : E) :
    Integrable (fun x => g.1 x * w x) ν :=
  (g.2.1.continuous.mul hw).integrable_of_hasCompactSupport g.2.2.mul_right

/-- `g ↦ ∫ g w dν` -/
noncomputable def lin (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (w : ℝ → ℝ) (hw : Continuous w) :
    E →ₗ[ℝ] ℝ where
  toFun g := ∫ x, g.1 x * w x ∂ν
  map_add' g h := by
    rw [← integral_add (E_int ν w hw g) (E_int ν w hw h)]
    congr 1
    ext x
    simp [add_mul]
  map_smul' c g := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1
    ext x
    simp [mul_assoc]

lemma smooth_prim (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ ∀ x, HasDerivAt Q (q x) x := by
  have hd : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, q y) (q x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable _ _)
      (hq.continuous.stronglyMeasurableAtFilter _ _) hq.continuous.continuousAt
  refine ⟨_, ?_, hd⟩
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [funext fun x => (hd x).deriv]
  exact hq

lemma core (b σ : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (hσ : ContDiff ℝ ∞ σ) (h0 : ∀ x, σ x ≠ 0)
    (π : Measure ℝ) (hπ : IsProbabilityMeasure π) (hst : IsStationary b σ π) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ x, 0 < p x) ∧
          π = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
  have A0 : ∀ x, σ x ^ 2 / 2 ≠ 0 := fun x => div_ne_zero (pow_ne_zero 2 (h0 x)) two_ne_zero
  have As : ContDiff ℝ ∞ (fun x => σ x ^ 2 / 2) := (hσ.pow 2).div_const 2
  obtain ⟨Q, Qs, Qd⟩ := smooth_prim (fun x => b x / (σ x ^ 2 / 2)) (hb.div As A0)
  obtain ⟨S, Ss, Sd⟩ := smooth_prim (fun x => Real.exp (-Q x)) Qs.neg.exp
  set m : ℝ → ℝ := fun x => Real.exp (Q x) / (σ x ^ 2 / 2) with hm
  have ms : ContDiff ℝ ∞ m := Qs.exp.div As A0
  have mpos : ∀ x, 0 < m x := fun x =>
    div_pos (Real.exp_pos _) (by have := h0 x; positivity)
  have mSs : ContDiff ℝ ∞ (fun x => m x * S x) := ms.mul Ss
  -- the annihilator
  have hker : ⨅ i : Fin 2, LinearMap.ker ((![lin volume m ms.continuous,
      lin volume _ mSs.continuous] : Fin 2 → (E →ₗ[ℝ] ℝ)) i) ≤
      LinearMap.ker (lin π (fun _ => 1) continuous_const) := by
    intro ψ hψ
    rw [Submodule.mem_iInf] at hψ
    have h1 : ∫ x, ψ.1 x * m x = 0 := hψ 0
    have h2 : ∫ x, ψ.1 x * (m x * S x) = 0 := hψ 1
    obtain ⟨Ψ, Ψs, Ψc, Ψd⟩ := prim (fun x => ψ.1 x * m x) (ψ.2.1.mul ms) ψ.2.2.mul_right h1
    have h3 : ∫ x, Ψ x * Real.exp (-Q x) = 0 := by
      have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := Ψ) (v := S)
        (u' := fun x => ψ.1 x * m x) (v' := fun x => Real.exp (-Q x))
        (fun x _ => Ψd x) (fun x _ => Sd x)
        ((Ψs.continuous.mul Qs.neg.exp.continuous).integrable_of_hasCompactSupport Ψc.mul_right)
        (((ψ.2.1.mul ms).continuous.mul Ss.continuous).integrable_of_hasCompactSupport
          ψ.2.2.mul_right.mul_right)
        ((Ψs.continuous.mul Ss.continuous).integrable_of_hasCompactSupport Ψc.mul_right)
      rw [this, neg_eq_zero, ← h2]
      congr 1
      ext x
      ring
    obtain ⟨φ, φs, φc, φd⟩ := prim (fun x => Ψ x * Real.exp (-Q x)) (Ψs.mul Qs.neg.exp)
      Ψc.mul_right h3
    have h4 := hst φ φs φc
    have d1 : deriv φ = fun x => Ψ x * Real.exp (-Q x) := funext fun x => (φd x).deriv
    have d2 : ∀ x, deriv (deriv φ) x = ψ.1 x * m x * Real.exp (-Q x) +
        Ψ x * (Real.exp (-Q x) * -(b x / (σ x ^ 2 / 2))) := by
      intro x
      rw [d1]
      exact ((Ψd x).mul (Qd x).neg.exp).deriv
    rw [LinearMap.mem_ker]
    change ∫ x, ψ.1 x * 1 ∂π = 0
    rw [← h4]
    congr 1
    ext x
    rw [d2, d1]
    have a0 := h0 x
    have e : Real.exp (Q x) * Real.exp (-Q x) = 1 := by rw [← Real.exp_add]; simp
    simp only [hm]
    field_simp
    linear_combination (-ψ.1 x) * e
  have hspan := mem_span_of_iInf_ker_le_ker hker
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan
  obtain ⟨c, hc⟩ := hspan
  rw [Fin.sum_univ_two] at hc
  set p : ℝ → ℝ := fun x => m x * (c 0 + c 1 * S x) with hp
  have ps : ContDiff ℝ ∞ p := ms.mul (contDiff_const.add (contDiff_const.mul Ss))
  have test : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, g x ∂π = ∫ x, g x * p x := by
    intro g hg hgc
    have h1 := LinearMap.congr_fun hc ⟨g, hg, hgc⟩
    have h2 : c 0 * (∫ x, g x * m x) + c 1 * (∫ x, g x * (m x * S x)) = ∫ x, g x * 1 ∂π := h1
    have i1 : Integrable fun x => g x * m x := E_int volume m ms.continuous ⟨g, hg, hgc⟩
    have i2 : Integrable fun x => g x * (m x * S x) :=
      E_int volume _ mSs.continuous ⟨g, hg, hgc⟩
    simp only [mul_one] at h2
    rw [← h2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    congr 1
    ext x
    simp only [hp]
    ring
  have pnn : ∀ x, 0 ≤ p x := by
    intro y
    by_contra hy
    rw [not_le] at hy
    have hU : {x | p x < 0} ∈ 𝓝 y := (isOpen_lt ps.continuous continuous_const).mem_nhds hy
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
    have g3' : ContDiff ℝ ∞ g := g3
    have gnn : ∀ x, 0 ≤ g x := fun x => (g4 (mem_range_self x)).1
    have h1 := test g g3' g2
    have h2 : 0 ≤ ∫ x, g x ∂π := integral_nonneg gnn
    have h3 : 0 < ∫ x, -(g x * p x) := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y)
        (g3'.continuous.mul ps.continuous).neg g2.mul_right.neg (fun x => ?_) ?_
      · by_cases hx : g x = 0
        · simp [hx]
        · have : p x < 0 := g1 (subset_tsupport g hx)
          have := mul_nonneg (gnn x) (neg_nonneg.mpr this.le)
          change 0 ≤ -(g x * p x)
          linarith
      · rw [g5]
        simpa using hy.ne
    rw [integral_neg] at h3
    linarith
  have hlf : IsLocallyFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (p x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal ps.continuous
  have heq : π = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
    refine eq_of_test _ _ fun g hg hgc => ?_
    rw [test g hg hgc, integral_withDensity_eq_integral_toReal_smul
      ps.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    ext x
    rw [ENNReal.toReal_ofReal (pnn x), smul_eq_mul, mul_comm]
  refine ⟨p, ps, fun y => lt_of_le_of_ne (pnn y) fun hy => ?_, heq⟩
  have Smono : StrictMono S := strictMono_of_deriv_pos fun x => by
    rw [(Sd x).deriv]; exact Real.exp_pos _
  have l : ∀ x, 0 ≤ c 0 + c 1 * S x := fun x => nonneg_of_mul_nonneg_right (pnn x) (mpos x)
  have l0 : c 0 + c 1 * S y = 0 := (mul_eq_zero.mp hy.symm).resolve_left (mpos y).ne'
  have s1 := Smono (show y < y + 1 by linarith)
  have s2 := Smono (show y - 1 < y by linarith)
  have c1 : c 1 = 0 := by
    have t1 := l (y + 1)
    have t2 := l (y - 1)
    apply le_antisymm
    · by_contra h
      rw [not_le] at h
      nlinarith
    · by_contra h
      rw [not_le] at h
      nlinarith
  have c0 : c 0 = 0 := by rw [c1] at l0; linarith
  have : p = fun _ => 0 := by ext x; simp [hp, c0, c1]
  rw [this] at heq
  have h1 : π univ = 1 := measure_univ
  rw [heq] at h1
  simp at h1

end C2_400787

theorem OMA.solution : type_of% @OMA.S_mo_400787_c2.main := C2_400787.core
