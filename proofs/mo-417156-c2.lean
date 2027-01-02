import OMAStatements.S_mo_417156_c2
import Mathlib

namespace MO417156C2
open OMA.S_mo_417156_c2
open scoped Manifold ContDiff InnerProductSpace Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M]

omit [ChartedSpace E M] in
/-- The initial vector of the unique shortest geodesic depends continuously on the endpoint. -/
theorem cont (p : M) (Exp : E → M) (γ : ℝ → M) (w : ℝ → E) (t₀ : ℝ) (h0 : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hE : Continuous Exp) (hγ : Continuous γ)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUniqueShortest Exp p (γ t) (w t)) :
    Filter.Tendsto w (𝓝[Set.Icc 0 1] t₀) (𝓝 (w t₀)) := by
  have hγ' : Filter.Tendsto γ (𝓝[Set.Icc 0 1] t₀) (𝓝 (γ t₀)) := hγ.continuousAt.mono_left nhdsWithin_le_nhds
  have hd : Filter.Tendsto (fun t => dist p (γ t)) (𝓝[Set.Icc 0 1] t₀) (𝓝 (dist p (γ t₀))) :=
    tendsto_const_nhds.dist hγ'
  have hmem : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, t ∈ Set.Icc (0 : ℝ) 1 := self_mem_nhdsWithin
  refine (isCompact_closedBall (0 : E) (dist p (γ t₀) + 1)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hmem, hd.eventually (gt_mem_nhds (lt_add_one _))] with t ht hlt
    rw [mem_closedBall_zero_iff, (hw t ht).1.2]
    exact hlt.le
  · intro y _ hy
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hy
    refine (hw t₀ h0).2 y ?_ ?_
    · refine tendsto_nhds_unique ((hE.tendsto y).comp hUy) ((hγ'.mono_left hU).congr' ?_)
      filter_upwards [hU hmem] with t ht
      exact (hw t ht).1.1.symm
    · refine tendsto_nhds_unique hUy.norm ((hd.mono_left hU).congr' ?_)
      filter_upwards [hU hmem] with t ht
      exact (hw t ht).1.2.symm

omit [FiniteDimensional ℝ E] in
theorem dExp_eq (Exp : E → M) (w : E) (h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Exp w) :
    dExp Exp w = fderiv ℝ (extChartAt 𝓘(ℝ, E) (Exp w) ∘ Exp) w := by
  have h2 : HasFDerivWithinAt (extChartAt 𝓘(ℝ, E) (Exp w) ∘ Exp) (dExp Exp w) (Set.range 𝓘(ℝ, E)) w :=
    h.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h2
  exact h2.fderiv.symm

omit [FiniteDimensional ℝ E] in
theorem velocity_eq (γ : ℝ → M) (t : ℝ) (h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
    velocity γ t = (fderiv ℝ (extChartAt 𝓘(ℝ, E) (γ t) ∘ γ) t) 1 := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E, L = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t : ℝ →L[ℝ] E) := ⟨_, rfl⟩
  have h1 : velocity γ t = L 1 := by rw [hL]; rfl
  have h2 : HasFDerivWithinAt (extChartAt 𝓘(ℝ, E) (γ t) ∘ γ) L (Set.range 𝓘(ℝ, ℝ)) t := by
    rw [hL]; exact h.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h2
  rw [h2.fderiv, h1]

end MO417156C2

open OMA.S_mo_417156_c2 MO417156C2 in
open scoped Manifold ContDiff InnerProductSpace Topology in
theorem OMA.solution : type_of% @OMA.S_mo_417156_c2.main := by
  intro E _ _ _ M _ _ _ p Exp γ w t₀ h0 hE hγ hp hw hs hb
  have hc := cont p Exp γ w t₀ h0 hE hγ.continuous hw
  have e0 : Exp (w t₀) = γ t₀ := (hw t₀ h0).1.1
  have hmem : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, t ∈ Set.Icc (0 : ℝ) 1 := self_mem_nhdsWithin
  -- the exponential map and the curve in a chart at `γ t₀`
  let φ := extChartAt 𝓘(ℝ, E) (γ t₀)
  have c1 : ContDiffAt ℝ ∞ (φ ∘ Exp) (w t₀) := by
    have := (contMDiffAt_iff_target.1 hs).2
    rw [e0] at this
    exact contMDiffAt_iff_contDiffAt.1 this
  have c2 : ContDiffAt ℝ ∞ (φ ∘ γ) t₀ :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_iff_target.1 (hγ t₀)).2
  have d1 : dExp Exp (w t₀) = fderiv ℝ (φ ∘ Exp) (w t₀) := by
    rw [dExp_eq Exp (w t₀) (hs.mdifferentiableAt (by simp)), e0]
  have d2 : velocity γ t₀ = fderiv ℝ (φ ∘ γ) t₀ 1 := velocity_eq γ t₀ ((hγ t₀).mdifferentiableAt (by simp))
  let A : E ≃L[ℝ] E := (LinearEquiv.ofBijective (dExp Exp (w t₀) : E →ₗ[ℝ] E) hb).toContinuousLinearEquiv
  have hA : ∀ u, A u = dExp Exp (w t₀) u := fun u => rfl
  have s1 : HasStrictFDerivAt (φ ∘ Exp) (A : E →L[ℝ] E) (w t₀) := by
    have := c1.hasStrictFDerivAt (by simp)
    rwa [← d1] at this
  have hg := s1.to_localInverse.hasFDerivAt
  have hγd : HasDerivWithinAt (φ ∘ γ) (velocity γ t₀) (Set.Icc 0 1) t₀ := by
    rw [d2]
    exact ((c2.differentiableAt (by simp)).hasFDerivAt.hasDerivAt).hasDerivWithinAt
  have hw' : HasDerivWithinAt w (A.symm (velocity γ t₀)) (Set.Icc 0 1) t₀ := by
    have hg' : HasFDerivAt (s1.localInverse (φ ∘ Exp) A (w t₀)) (A.symm : E →L[ℝ] E) ((φ ∘ γ) t₀) := by
      have : (φ ∘ Exp) (w t₀) = (φ ∘ γ) t₀ := congrArg φ e0
      rwa [this] at hg
    have h1 := hg'.comp_hasDerivWithinAt t₀ hγd
    have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ ∘ Exp) (w t) = (φ ∘ γ) t := fun t ht =>
      congrArg φ (hw t ht).1.1
    have h3 : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, w t = (s1.localInverse (φ ∘ Exp) A (w t₀) ∘ (φ ∘ γ)) t := by
      filter_upwards [hc.eventually s1.eventually_left_inverse, hmem] with t ht1 ht2
      rw [Function.comp_apply, ← h2 t ht2, ht1]
    exact h1.congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin h0)
  have hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < dist p (γ t) := fun t ht => dist_pos.2 (hp t ht).symm
  have n0 : ‖w t₀‖ = dist p (γ t₀) := (hw t₀ h0).1.2
  have r0 := hr t₀ h0
  have hdist : HasDerivWithinAt (fun t => dist p (γ t))
      ⟪(dist p (γ t₀))⁻¹ • w t₀, A.symm (velocity γ t₀)⟫_ℝ (Set.Icc 0 1) t₀ := by
    have h1 := (hw'.norm_sq).sqrt (by rw [n0]; positivity)
    have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p (γ t) = √(‖w t‖ ^ 2) := fun t ht => by
      rw [Real.sqrt_sq (norm_nonneg _), (hw t ht).1.2]
    refine (h1.congr h2 (h2 t₀ h0)).congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg _), n0, real_inner_smul_left]
    field_simp
  refine ⟨A.symm (velocity γ t₀), ⟨?_, hw', hdist, ?_⟩, ?_⟩
  · rw [← hA, A.apply_symm_apply]
  · refine ((hdist.inv r0.ne').smul hw').congr_deriv ?_
    simp only [smul_sub, smul_smul, Pi.inv_apply]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  · rintro u ⟨hu, -⟩
    rw [← hA] at hu
    rw [← hu, A.symm_apply_apply]
