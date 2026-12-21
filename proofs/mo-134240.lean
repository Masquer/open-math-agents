import OMAStatements.S_mo_134240
import Mathlib

namespace OMA.MO134240

open OMA.S_mo_134240

open OMA.S_mo_134240

open MeasureTheory Filter Topology
open scoped ContDiff
open OMA.S_mo_134240
theorem main' : 
    ∀ (N : ℕ) (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ) (f₀ : Vec N × Vec N → ℝ),
    (∀ u e, 0 ≤ B u e) → Measurable f → (∀ z, 0 ≤ f z) → Measurable f₀ → (∀ y, 0 ≤ f₀ y) →
    LocallyIntegrableOn f (Set.Ici (0:ℝ) ×ˢ Set.univ) → LocallyIntegrable f₀ →
    (∀ᵐ z ∂(volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)),
      Integrable (gainIntegrand B f z) (collMeasure N) ∧
        Integrable (lossIntegrand B f z) (collMeasure N)) →
    LocallyIntegrableOn (gain B f) (Set.Ici (0:ℝ) ×ˢ Set.univ) →
    LocallyIntegrableOn (loss B f) (Set.Ici (0:ℝ) ×ˢ Set.univ) →
    IsRenormalizedSolution B f f₀ → IsWeakSolution B f f₀
    := by
  intro N B f f₀ _ hf hf0 hf₀ hf₀0 hfl hf₀l _ hgl hll hren ψ hψ
  have hD : ∀ ε : ℝ, 0 ≤ ε → ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun y : ℝ => y / (1 + y * ε)) (1 / (1 + s * ε) ^ 2) s := by
    intro ε hε s hs
    have hpos : (0 : ℝ) < 1 + s * ε := by positivity
    have h : HasDerivAt (fun y : ℝ => y / (1 + y * ε))
        ((1 * (1 + s * ε) - s * (1 * ε)) / (1 + s * ε) ^ 2) s :=
      (hasDerivAt_id' s).div (((hasDerivAt_id' s).mul_const ε).const_add 1) hpos.ne'
    rw [show (1 * (1 + s * ε) - s * (1 * ε)) = 1 by ring] at h
    exact h
  have hex : ∃ b : ℕ → ℝ → ℝ, (∀ n, IsRenormalizer (b n)) ∧ (∀ n, Measurable (b n)) ∧
      (∀ n s, 0 ≤ s → ‖b n s‖ ≤ s) ∧ (∀ n s, 0 ≤ s → ‖deriv (b n) s‖ ≤ 1) ∧
      (∀ s, 0 ≤ s → Tendsto (fun n => b n s) atTop (𝓝 s)) ∧
      (∀ s, 0 ≤ s → Tendsto (fun n => deriv (b n) s) atTop (𝓝 1)) := by
    have hε0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hε1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) := fun n => by
      rw [div_le_one (by positivity)]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hεt : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun n y => y / (1 + y * (1 / ((n : ℝ) + 1))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      refine ⟨by simp, fun s hs => (hD _ (hε0 n).le s hs).differentiableAt, ?_,
        1 / (1 / ((n : ℝ) + 1)), ?_⟩
      · have hc : ContinuousOn (fun s : ℝ => 1 / (1 + s * (1 / ((n : ℝ) + 1))) ^ 2)
            (Set.Ici 0) :=
          ContinuousOn.div continuousOn_const (by fun_prop) (fun s hs => by
            have hs' : (0 : ℝ) ≤ s := hs
            positivity)
        exact hc.congr (fun s hs => (hD _ (hε0 n).le s hs).deriv)
      · intro s hs
        have hε := hε0 n
        rw [(hD _ hε.le s hs).deriv, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_le_div_iff₀ (by positivity) hε]
        nlinarith [mul_nonneg hs hε.le, sq_nonneg (s * (1 / ((n : ℝ) + 1))), hε1 n]
    · intro n
      fun_prop
    · intro n s hs
      have hε := (hε0 n).le
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self hs (by nlinarith [mul_nonneg hs hε])
    · intro n s hs
      have hε := (hε0 n).le
      rw [(hD _ hε s hs).deriv, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith [mul_nonneg hs hε, sq_nonneg (s * (1 / ((n : ℝ) + 1)))]
    · intro s _
      have h : Tendsto (fun n : ℕ => s / (1 + s * (1 / ((n : ℝ) + 1)))) atTop
          (𝓝 (s / (1 + s * 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hεt))
          (by norm_num)
      rw [show s / (1 + s * 0) = s by simp] at h
      exact h
    · intro s hs
      have e : (fun n : ℕ => deriv (fun y : ℝ => y / (1 + y * (1 / ((n : ℝ) + 1)))) s) =
          fun n : ℕ => 1 / (1 + s * (1 / ((n : ℝ) + 1))) ^ 2 :=
        funext fun n => (hD _ (hε0 n).le s hs).deriv
      rw [e]
      have h : Tendsto (fun n : ℕ => 1 / (1 + s * (1 / ((n : ℝ) + 1))) ^ 2) atTop
          (𝓝 (1 / (1 + s * 0) ^ 2)) :=
        tendsto_const_nhds.div ((tendsto_const_nhds.add (tendsto_const_nhds.mul hεt)).pow 2)
          (by norm_num)
      rw [show (1 : ℝ) / (1 + s * 0) ^ 2 = 1 by simp] at h
      exact h
  obtain ⟨b, hb, hbm, hbn, hdn, hbl, hdl⟩ := hex
  have hAc : IsClosed (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
    isClosed_Ici.prod isClosed_univ
  have hSA : Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N)) ⊆
      Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N)) :=
    Set.prod_mono Set.Ioi_subset_Ici_self le_rfl
  have hL : ∀ g φ : Phase N → ℝ,
      LocallyIntegrableOn g (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) →
      Continuous φ → HasCompactSupport φ →
      IntegrableOn (fun z => g z * φ z)
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) := by
    intro g φ hg hφc hφs
    obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφs
    have hK : IsCompact (tsupport φ ∩ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
      hφs.isCompact.inter_right hAc
    have h1 : IntegrableOn g
        (tsupport φ ∩ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
      hg.integrableOn_compact_subset Set.inter_subset_right hK
    have h2 : IntegrableOn (fun z => g z * φ z)
        (tsupport φ ∩ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
      Integrable.mul_bdd (c := C) h1 hφc.aestronglyMeasurable (ae_of_all _ hC)
    have h3 : IntegrableOn (fun z => g z * φ z)
        (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
      h2.of_forall_sdiff_eq_zero hAc.measurableSet (fun z hz => by
        have hz' : z ∉ tsupport φ := fun h => hz.2 ⟨h, hz.1⟩
        simp [image_eq_zero_of_notMem_tsupport hz'])
    exact h3.mono_set hSA
  have hψc : Continuous ψ := hψ.1.continuous
  have hTc : Continuous (transport ψ) := by
    unfold transport
    exact (hψ.1.continuous_fderiv (by simp)).clm_apply (by fun_prop)
  have hTs : HasCompactSupport (transport ψ) :=
    HasCompactSupport.intro (hψ.2.fderiv (𝕜 := ℝ)).isCompact (fun z hz => by
      simp [transport, image_eq_zero_of_notMem_tsupport hz])
  have hψ0c : Continuous (fun y : Vec N × Vec N => ψ (0, y)) := by fun_prop
  have hψ0s : HasCompactSupport (fun y : Vec N × Vec N => ψ (0, y)) :=
    HasCompactSupport.intro (hψ.2.isCompact.image continuous_snd) (fun y hy => by
      show ψ (0, y) = 0
      exact image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(0, y), h, rfl⟩))
  have hI1 : IntegrableOn (fun z => f z * transport ψ z)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) := hL f _ hfl hTc hTs
  have hI2 : IntegrableOn (fun z => Q B f z * ψ z)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) := by
    have h := (hL _ _ hgl hψc hψ.2).sub (hL _ _ hll hψc hψ.2)
    refine h.congr (ae_of_all _ fun z => ?_)
    simp only [Q, Pi.sub_apply]
    ring
  have hI0 : Integrable (fun y : Vec N × Vec N => f₀ y * ψ (0, y)) := by
    simpa only [smul_eq_mul] using
      hf₀l.integrable_smul_right_of_hasCompactSupport hψ0c hψ0s
  have hQm : AEStronglyMeasurable (Q B f)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N)))) :=
    (hgl.aestronglyMeasurable.sub hll.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hSA le_rfl)
  have hlim1 : Tendsto (fun n : ℕ =>
        ∫ z in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N)),
          b n (f z) * transport ψ z + deriv (b n) (f z) * Q B f z * ψ z) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N)),
        f z * transport ψ z + Q B f z * ψ z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖f z * transport ψ z‖ + ‖Q B f z * ψ z‖) (fun n => ?_) (hI1.norm.add hI2.norm)
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · exact (((hbm n).comp hf).aestronglyMeasurable.mul hTc.aestronglyMeasurable).add
        (((((measurable_deriv (b n)).comp hf).aestronglyMeasurable).mul hQm).mul
          hψc.aestronglyMeasurable)
    · have e1 : ‖b n (f z) * transport ψ z‖ ≤ ‖f z * transport ψ z‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (hf0 z)]
        exact mul_le_mul_of_nonneg_right (hbn n _ (hf0 z)) (norm_nonneg _)
      have e2 : ‖deriv (b n) (f z) * Q B f z * ψ z‖ ≤ ‖Q B f z * ψ z‖ := by
        rw [mul_assoc, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hdn n _ (hf0 z))
      exact (norm_add_le _ _).trans (add_le_add e1 e2)
    · have h := ((hbl (f z) (hf0 z)).mul_const (transport ψ z)).add
        (((hdl (f z) (hf0 z)).mul_const (Q B f z)).mul_const (ψ z))
      rw [one_mul] at h
      exact h
  have hlim2 : Tendsto (fun n : ℕ => ∫ y, b n (f₀ y) * ψ (0, y)) atTop
      (𝓝 (∫ y, f₀ y * ψ (0, y))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖f₀ y * ψ (0, y)‖) (fun n => ?_) hI0.norm
      (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · exact ((hbm n).comp hf₀).aestronglyMeasurable.mul hψ0c.aestronglyMeasurable
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (hf₀0 y)]
      exact mul_le_mul_of_nonneg_right (hbn n _ (hf₀0 y)) (norm_nonneg _)
    · exact (hbl (f₀ y) (hf₀0 y)).mul_const (ψ (0, y))
  have h0 : ∀ n : ℕ,
      (∫ z in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N)),
        b n (f z) * transport ψ z + deriv (b n) (f z) * Q B f z * ψ z) +
      ∫ y, b n (f₀ y) * ψ (0, y) = 0 := fun n => hren (b n) (hb n) ψ hψ
  exact tendsto_nhds_unique ((hlim1.add hlim2).congr h0) tendsto_const_nhds

end OMA.MO134240

theorem OMA.solution : type_of% @OMA.S_mo_134240.main := by
  exact OMA.MO134240.main'
