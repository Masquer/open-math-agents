import OMAStatements.S_arxiv_2109_02397_c2
import Mathlib

namespace Cloak2109
open Set MeasureTheory OMA.S_arxiv_2109_02397_c2 Real

/-! ### The inverse of the Euler-Lagrange function -/

noncomputable def H (p y : ℝ) : ℝ := (y + 1 / y) ^ (p - 1) * (y ^ 2 - 1)

lemma base_ge {y : ℝ} (hy : 1 ≤ y) : 1 ≤ y + 1 / y := by
  have : 0 < 1 / y := by positivity
  linarith

lemma H_mono {p : ℝ} (hp : 1 ≤ p) : StrictMonoOn (H p) (Ici 1) := by
  intro x hx y hy hxy
  have hx1 : (1:ℝ) ≤ x := hx
  have hy1 : (1:ℝ) ≤ y := hy
  have h1 : x + 1 / x ≤ y + 1 / y := by
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have : y + 1 / y - (x + 1 / x) = (y - x) * (x * y - 1) / (x * y) := by field_simp; ring
    have h2 : 0 ≤ (y - x) * (x * y - 1) / (x * y) := by
      apply div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    linarith
  have h2 : (x + 1 / x) ^ (p - 1) ≤ (y + 1 / y) ^ (p - 1) :=
    Real.rpow_le_rpow (by linarith [base_ge hx1]) h1 (by linarith)
  have h3 : 0 < (y + 1 / y) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith [base_ge hy1]) _
  unfold H
  calc (x + 1 / x) ^ (p - 1) * (x ^ 2 - 1) ≤ (y + 1 / y) ^ (p - 1) * (x ^ 2 - 1) :=
        mul_le_mul_of_nonneg_right h2 (by nlinarith)
    _ < _ := mul_lt_mul_of_pos_left (by nlinarith) h3

lemma H_cont (p : ℝ) : ContinuousOn (H p) (Ici 1) := by
  intro y hy
  have hy1 : (1:ℝ) ≤ y := hy
  have h0 : y ≠ 0 := by linarith
  have h1 : y + 1 / y ≠ 0 := by linarith [base_ge hy1]
  have : ContinuousAt (H p) y := by
    unfold H
    have a1 : ContinuousAt (fun y : ℝ => y + 1 / y) y := by fun_prop (disch := exact h0)
    exact (a1.rpow_const (Or.inl h1)).mul (by fun_prop)
  exact this.continuousWithinAt

lemma H_img {p : ℝ} (hp : 1 ≤ p) : H p '' Ici 1 = Ici 0 := by
  have h1 : H p 1 = 0 := by simp [H]
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_Ici, ← h1]
    exact (H_mono hp).monotoneOn self_mem_Ici hy hy
  · intro c hc
    have hc0 : (0:ℝ) ≤ c := hc
    have hs : 1 ≤ √(c + 1) := by rw [Real.one_le_sqrt]; linarith
    have hv : c ≤ H p (√(c + 1)) := by
      unfold H
      rw [Real.sq_sqrt (by linarith)]
      have := Real.one_le_rpow (base_ge hs) (by linarith : 0 ≤ p - 1)
      nlinarith
    have := intermediate_value_Icc hs ((H_cont p).mono Icc_subset_Ici_self)
    obtain ⟨y, hy, rfl⟩ := this ⟨by rw [h1]; exact hc0, hv⟩
    exact ⟨y, hy.1, rfl⟩

lemma exists_inv {p : ℝ} (hp : 1 ≤ p) : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ c, 0 ≤ c → 1 ≤ K c ∧ H p (K c) = c := by
  let E := (StrictMonoOn.orderIso (H p) (Ici 1) (H_mono hp)).trans (OrderIso.setCongr _ _ (H_img hp))
  refine ⟨fun c => (E.symm ⟨max c 0, le_max_right c 0⟩ : ℝ), ?_, ?_⟩
  · refine continuous_subtype_val.comp (E.symm.continuous.comp ?_)
    exact Continuous.subtype_mk (by fun_prop) _
  · intro c hc
    refine ⟨(E.symm ⟨max c 0, le_max_right c 0⟩).2, ?_⟩
    have := congrArg Subtype.val (E.apply_symm_apply ⟨max c 0, le_max_right c 0⟩)
    exact this.trans (max_eq_left hc)

lemma exists_profile {ε p : ℝ} (h0 : 0 < ε) (h2 : ε ≤ 1 / 2) (hp : 1 ≤ p) :
    ∃ (C : ℝ) (b : ℝ → ℝ), 0 ≤ C ∧ Continuous b ∧ ∫ r in ε..1, b r = Real.log 2 ∧
      ∀ r ∈ Icc ε 1, 0 < b r ∧ r * b r ≤ 1 ∧
        ((r * b r) + 1 / (r * b r)) ^ (p - 1) * (1 / (r * b r) ^ 2 - 1) = C / r ^ 2 := by
  obtain ⟨K, hK, hK1⟩ := exists_inv hp
  have h1 : ε ≤ 1 := by linarith
  let m : ℝ → ℝ := fun r => max r ε
  have hm : ∀ r, 0 < m r := fun r => lt_of_lt_of_le h0 (le_max_right _ _)
  have hmr : ∀ r ∈ Icc ε 1, m r = r := fun r hr => max_eq_left hr.1
  let B : ℝ → ℝ → ℝ := fun C r => 1 / (m r * K (max C 0 / m r ^ 2))
  have hKp : ∀ C r, 1 ≤ K (max C 0 / m r ^ 2) := fun C r =>
    (hK1 _ (div_nonneg (le_max_right _ _) (sq_nonneg _))).1
  have hB : Continuous (Function.uncurry B) := by
    have hmc : Continuous m := by fun_prop
    have e1 : Continuous fun q : ℝ × ℝ => max q.1 0 / m q.2 ^ 2 :=
      Continuous.div (by fun_prop) (by fun_prop) (fun q => (pow_pos (hm _) 2).ne')
    exact Continuous.div continuous_const ((by fun_prop : Continuous fun q : ℝ × ℝ => m q.2).mul (hK.comp e1))
      (fun q => (mul_pos (hm _) (by linarith [hKp q.1 q.2])).ne')
  have hΨ : Continuous fun C => ∫ r in ε..1, B C r :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hB ε 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ h0]; linarith)
  have hinj := (H_mono hp).injOn
  have hΨ0 : ∫ r in ε..1, B 0 r = Real.log (1 / ε) := by
    rw [← integral_inv_of_pos h0 one_pos]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le h1] at hr
    have hk : K 0 = 1 := hinj (hK1 0 le_rfl).1 self_mem_Ici (by rw [(hK1 0 le_rfl).2]; simp [H])
    simp only [B, max_self, zero_div, hk, hmr r hr, mul_one, one_div]
  set M := Real.log (1 / ε) / Real.log 2 with hM
  have hM1 : 1 ≤ M := by rw [hM, le_div_iff₀ hlog2]; linarith
  have hHM : 0 ≤ H p M := by have := H_img hp; rw [← mem_Ici, ← this]; exact ⟨M, hM1, rfl⟩
  have hΨ1 : ∫ r in ε..1, B (H p M) r ≤ Real.log 2 := by
    have : ∫ r in ε..1, B (H p M) r ≤ ∫ r in ε..1, r⁻¹ * M⁻¹ := by
      apply intervalIntegral.integral_mono_on h1
      · exact (hB.comp (by fun_prop : Continuous fun r : ℝ => (H p M, r))).intervalIntegrable _ _
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le h1]
        intro r hr
        have : r ≠ 0 := by linarith [hr.1]
        exact ((continuousAt_inv₀ this).mul continuousAt_const).continuousWithinAt
      · intro r hr
        have hr0 : 0 < r := by linarith [hr.1]
        simp only [B, hmr r hr, max_eq_left hHM]
        have hq := hK1 (H p M / r ^ 2) (by positivity)
        have : M ≤ K (H p M / r ^ 2) := by
          rw [← (H_mono hp).le_iff_le hM1 hq.1, hq.2, le_div_iff₀ (by positivity)]
          have : r ^ 2 ≤ 1 := by nlinarith [hr.2]
          nlinarith
        rw [one_div, ← mul_inv]
        apply inv_anti₀ (by positivity)
        exact mul_le_mul_of_nonneg_left this hr0.le
    rw [intervalIntegral.integral_mul_const, integral_inv_of_pos h0 one_pos] at this
    have e : Real.log (1 / ε) * M⁻¹ = Real.log 2 := by
      rw [hM]; have : Real.log (1 / ε) ≠ 0 := by linarith
      field_simp
    linarith
  obtain ⟨C, hC, hCv⟩ := intermediate_value_Icc' hHM hΨ.continuousOn ⟨hΨ1, by rw [hΨ0]; exact hL⟩
  refine ⟨C, B C, hC.1, hB.comp (by fun_prop : Continuous fun r : ℝ => (C, r)), hCv, ?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith [hr.1]
  have hq := hK1 (C / r ^ 2) (by have := hC.1; positivity)
  have hk0 : 0 < K (C / r ^ 2) := by linarith [hq.1]
  have hb : B C r = 1 / (r * K (C / r ^ 2)) := by simp only [B, hmr r hr, max_eq_left hC.1]
  have hb2 : r * B C r = 1 / K (C / r ^ 2) := by rw [hb]; field_simp
  refine ⟨by rw [hb]; positivity, ?_, ?_⟩
  · rw [hb2, div_le_one hk0]; exact hq.1
  · rw [hb2]
    refine Eq.trans ?_ hq.2
    rw [H, one_div_one_div, add_comm]
    congr 1
    field_simp

/-! ### Pointwise inequality -/

lemma det_eq (D : ℂ →L[ℝ] ℂ) : D.det = (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

lemma D_apply (D : ℂ →L[ℝ] ℂ) (z : ℂ) : D z = z.re * D 1 + z.im * D Complex.I := by
  have : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.re_add_im]
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]; simp

lemma det_z (D : ℂ →L[ℝ] ℂ) (z : ℂ) : ‖z‖ ^ 2 * D.det =
    (D z).re * (D (z * Complex.I)).im - (D z).im * (D (z * Complex.I)).re := by
  rw [det_eq, D_apply D z, D_apply D (z * Complex.I), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

lemma tr_z (D : ℂ →L[ℝ] ℂ) (z : ℂ) : ‖z‖ ^ 2 * (‖D 1‖ ^ 2 + ‖D Complex.I‖ ^ 2) =
    ‖D z‖ ^ 2 + ‖D (z * Complex.I)‖ ^ 2 := by
  rw [D_apply D z, D_apply D (z * Complex.I)]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

lemma key_real {α β γ δ u v R a d : ℝ} (hR : 0 < R) (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 < u ^ 2 + v ^ 2)
    (hd : 0 < d) (hdet : d ^ 2 * R ^ 2 = (α * δ - β * γ) ^ 2) :
    a + 1 / a + (1 - a ^ 2) * (2 * ((δ * u - γ * v) / (u ^ 2 + v ^ 2)) / a -
      R * d / (u ^ 2 + v ^ 2) / a ^ 2 - 1 / a) ≤ (α ^ 2 + β ^ 2 + (γ ^ 2 + δ ^ 2)) / R / d := by
  set q := γ ^ 2 + δ ^ 2 with hq
  have hq0 : 0 < q := by
    rcases (by positivity : 0 ≤ q).eq_or_lt with h | h
    · have h1 : γ = 0 := by nlinarith [sq_nonneg γ, sq_nonneg δ]
      have h2 : δ = 0 := by nlinarith [sq_nonneg γ, sq_nonneg δ]
      rw [h1, h2] at hdet
      have : 0 < d ^ 2 * R ^ 2 := by positivity
      nlinarith
    · exact h
  set V := q / (R * d) with hV
  have hV0 : 0 < V := by positivity
  have e1 : V + 1 / V ≤ (α ^ 2 + β ^ 2 + q) / R / d := by
    have : (α ^ 2 + β ^ 2) * q ≥ d ^ 2 * R ^ 2 := by rw [hdet, hq]; nlinarith [sq_nonneg (α * γ + β * δ)]
    have h2 : R * d / q ≤ (α ^ 2 + β ^ 2) / (R * d) := by
      rw [div_le_div_iff₀ hq0 (by positivity)]; nlinarith
    rw [hV, one_div_div, div_div, add_div _ q]; linarith
  have e2 : a + 1 / a + (1 - a ^ 2) * (V - 1 / a) ≤ V + 1 / V := by
    have : V + 1 / V - (a + 1 / a + (1 - a ^ 2) * (V - 1 / a)) = (a * V - 1) ^ 2 / V := by field_simp; ring
    have : 0 ≤ (a * V - 1) ^ 2 / V := by positivity
    linarith
  have e3 : 2 * ((δ * u - γ * v) / (u ^ 2 + v ^ 2)) / a - R * d / (u ^ 2 + v ^ 2) / a ^ 2 ≤ V := by
    set W := u ^ 2 + v ^ 2
    set J := R * d / W with hJ
    set θ := (δ * u - γ * v) / W with hθ
    have hJ0 : 0 < J := by positivity
    have h1 : θ ^ 2 ≤ J * V := by
      have : J * V = q / W := by rw [hJ, hV]; field_simp
      rw [this, hθ, div_pow, div_le_div_iff₀ (by positivity) hw]
      have : (δ * u - γ * v) ^ 2 ≤ q * W := by nlinarith [sq_nonneg (δ * v + γ * u)]
      nlinarith
    have h2 : V - (2 * θ / a - J / a ^ 2) = ((J / a - θ) ^ 2 + (J * V - θ ^ 2)) / J := by field_simp; ring
    have : 0 ≤ ((J / a - θ) ^ 2 + (J * V - θ ^ 2)) / J := div_nonneg (by nlinarith [sq_nonneg (J / a - θ)]) hJ0.le
    linarith
  have h4 : 0 ≤ 1 - a ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e3 h4]

/-- angular speed -/
noncomputable def ang (Φ : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ Φ z (z * Complex.I) / Φ z

lemma pointwise (Φ : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0) (hw : Φ z ≠ 0) (hd : (fderiv ℝ Φ z).det ≠ 0) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    a + 1 / a + (1 - a ^ 2) * (2 * (ang Φ z).im / a - ‖z‖ ^ 2 * |(fderiv ℝ Φ z).det| / ‖Φ z‖ ^ 2 / a ^ 2 - 1 / a)
      ≤ anisotropy Φ z := by
  have hR : 0 < ‖z‖ ^ 2 := by positivity
  have h := det_z (fderiv ℝ Φ z) z
  have h2 := tr_z (fderiv ℝ Φ z) z
  have hW : ‖Φ z‖ ^ 2 = (Φ z).re ^ 2 + (Φ z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hW0 : 0 < (Φ z).re ^ 2 + (Φ z).im ^ 2 := by rw [← hW]; positivity
  have key := key_real (α := (fderiv ℝ Φ z z).re) (β := (fderiv ℝ Φ z z).im)
    (γ := (fderiv ℝ Φ z (z * Complex.I)).re) (δ := (fderiv ℝ Φ z (z * Complex.I)).im)
    (u := (Φ z).re) (v := (Φ z).im) hR ha ha1 hW0 (abs_pos.2 hd) (by rw [sq_abs, ← h]; ring)
  have e1 : (ang Φ z).im = ((fderiv ℝ Φ z (z * Complex.I)).im * (Φ z).re -
      (fderiv ℝ Φ z (z * Complex.I)).re * (Φ z).im) / ((Φ z).re ^ 2 + (Φ z).im ^ 2) := by
    rw [ang, Complex.div_im, Complex.normSq_apply]; ring
  have e2 : anisotropy Φ z = ((fderiv ℝ Φ z z).re ^ 2 + (fderiv ℝ Φ z z).im ^ 2 +
      ((fderiv ℝ Φ z (z * Complex.I)).re ^ 2 + (fderiv ℝ Φ z (z * Complex.I)).im ^ 2)) / ‖z‖ ^ 2 /
        |(fderiv ℝ Φ z).det| := by
    rw [anisotropy]
    congr 1
    rw [eq_div_iff hR.ne', mul_comm, h2]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [e1, e2, hW]
  exact key

/-! ### Polar coordinates -/

lemma symm_eq (q : ℝ × ℝ) : Complex.polarCoord.symm q = circleMap 0 q.1 q.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring

lemma mem_ann {ε r : ℝ} (h0 : 0 < ε) (hr : r ∈ Icc ε 1) (ω : ℝ) : circleMap 0 r ω ∈ annulus ε := by
  have : |r| = r := abs_of_pos (by linarith [hr.1])
  simp [annulus, norm_circleMap_zero, this, hr.1, hr.2]

lemma closed_ann (ε : ℝ) : IsClosed (annulus ε) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma compact_ann (ε : ℝ) : IsCompact (annulus ε) :=
  (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (closed_ann ε) (fun z hz => by simpa using hz.2)

lemma circ_cont : Continuous fun q : ℝ × ℝ => circleMap 0 q.1 q.2 := by
  unfold circleMap; fun_prop

lemma polar {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (F : ℂ → ℝ) (hF : ContinuousOn F (annulus ε)) :
    ∫ z in annulus ε, F z = ∫ r in ε..1, r * ∫ ω in (-π)..π, F (circleMap 0 r ω) := by
  rw [← integral_indicator (closed_ann ε).measurableSet, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have e1 : ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, q.1 • (annulus ε).indicator F (Complex.polarCoord.symm q) =
      ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, (Icc ε 1 ×ˢ (univ : Set ℝ)).indicator
        (fun q => q.1 * F (circleMap 0 q.1 q.2)) q := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    rintro ⟨r, ω⟩ ⟨hr, -⟩
    have hr0 : 0 < r := hr
    simp only [symm_eq, smul_eq_mul]
    by_cases h : r ∈ Icc ε 1
    · rw [indicator_of_mem (mem_ann h0 h ω), indicator_of_mem (by exact ⟨h, trivial⟩)]
    · rw [indicator_of_notMem, indicator_of_notMem, mul_zero]
      · exact fun h' => h h'.1
      · intro h'
        simp only [annulus, mem_setOf_eq, norm_circleMap_zero, abs_of_pos hr0] at h'
        exact h h'
  rw [e1, setIntegral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
  have e2 : Ioi (0:ℝ) ×ˢ Ioo (-π) π ∩ Icc ε 1 ×ˢ (univ : Set ℝ) = Icc ε 1 ×ˢ Ioo (-π) π := by
    ext ⟨r, ω⟩
    simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨by linarith [h'.1], h⟩, h'⟩
  have hc : ContinuousOn (fun q : ℝ × ℝ => q.1 * F (circleMap 0 q.1 q.2)) (Icc ε 1 ×ˢ Icc (-π) π) := by
    apply continuousOn_fst.mul
    exact hF.comp circ_cont.continuousOn (fun q hq => mem_ann h0 hq.1 q.2)
  have hi : IntegrableOn (fun q : ℝ × ℝ => q.1 * F (circleMap 0 q.1 q.2)) (Icc ε 1 ×ˢ Ioo (-π) π) :=
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono le_rfl Ioo_subset_Icc_self)
  rw [e2, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hi),
    intervalIntegral.integral_of_le h1, integral_Icc_eq_integral_Ioc]
  congr 1
  ext r
  simp only
  rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]

lemma polar_rad {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc ε 1)) :
    ∫ z in annulus ε, g ‖z‖ = 2 * π * ∫ r in ε..1, r * g r := by
  rw [polar h0 h1 (fun z => g ‖z‖) (hg.comp continuous_norm.continuousOn (fun z hz => hz)),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le h1] at hr
  simp only [norm_circleMap_zero, abs_of_pos (by linarith [hr.1] : 0 < r), intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-! ### Winding number -/

lemma cont_fderiv {ε : ℝ} {Φ : ℂ → ℂ} (h : Admissible ε Φ) : ContinuousOn (fderiv ℝ Φ) (annulus ε) := by
  obtain ⟨U, hU, hs, hc⟩ := h.smooth
  exact (hc.continuousOn_fderiv_of_isOpen hU le_rfl).mono hs

lemma diff_at {ε : ℝ} {Φ : ℂ → ℂ} (h : Admissible ε Φ) {z : ℂ} (hz : z ∈ annulus ε) :
    DifferentiableAt ℝ Φ z := by
  obtain ⟨U, hU, hs, hc⟩ := h.smooth
  exact (hc.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hs hz))

lemma ne_zero' {ε : ℝ} {Φ : ℂ → ℂ} (h : Admissible ε Φ) {z : ℂ} (hz : z ∈ annulus ε) : Φ z ≠ 0 := by
  have := (h.bij.mapsTo hz).1
  intro h0
  rw [h0, norm_zero] at this
  norm_num at this

lemma cont_ang {ε : ℝ} {Φ : ℂ → ℂ} (h : Admissible ε Φ) : ContinuousOn (ang Φ) (annulus ε) := by
  apply ContinuousOn.div
  · exact (cont_fderiv h).clm_apply (by fun_prop)
  · exact fun z hz => (diff_at h hz).continuousAt.continuousWithinAt
  · exact fun z hz => ne_zero' h hz

lemma hasDeriv_circ {ε : ℝ} (h0 : 0 < ε) {Φ : ℂ → ℂ} (h : Admissible ε Φ) {r : ℝ} (hr : r ∈ Icc ε 1) (ω : ℝ) :
    HasDerivAt (fun ω => Φ (circleMap 0 r ω)) (fderiv ℝ Φ (circleMap 0 r ω) (circleMap 0 r ω * Complex.I)) ω :=
  (diff_at h (mem_ann h0 hr ω)).hasFDerivAt.comp_hasDerivAt ω (hasDerivAt_circleMap 0 r ω)

lemma exp_wind {ε : ℝ} (h0 : 0 < ε) {Φ : ℂ → ℂ} (h : Admissible ε Φ) {r : ℝ} (hr : r ∈ Icc ε 1) :
    Complex.exp (∫ ω in (-π)..π, ang Φ (circleMap 0 r ω)) = 1 := by
  have hc : Continuous fun ω => ang Φ (circleMap 0 r ω) :=
    (cont_ang h).comp_continuous (continuous_circleMap 0 r) (fun ω => mem_ann h0 hr ω)
  let I : ℝ → ℂ := fun t => ∫ ω in (-π)..t, ang Φ (circleMap 0 r ω)
  have hI : ∀ t, HasDerivAt I (ang Φ (circleMap 0 r t)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hG : ∀ t, HasDerivAt (fun t => Φ (circleMap 0 r t) * Complex.exp (-I t)) 0 t := by
    intro t
    have h1 := (hasDeriv_circ h0 h hr t).mul ((hI t).neg.cexp)
    have := ne_zero' h (mem_ann h0 hr t)
    refine h1.congr_deriv ?_
    unfold ang; field_simp; ring
  have hk := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) π (-π)
  have hper : circleMap 0 r π = circleMap 0 r (-π) := by
    have := periodic_circleMap 0 r (-π)
    rw [← this]; congr 1; ring
  have hI0 : I (-π) = 0 := intervalIntegral.integral_same
  simp only [hper, hI0, neg_zero, Complex.exp_zero, mul_one] at hk
  have hne := ne_zero' h (mem_ann h0 hr (-π))
  have h3 : Complex.exp (-I π) = 1 := by
    apply mul_left_cancel₀ hne; rw [hk, mul_one]
  rw [Complex.exp_neg, inv_eq_one] at h3
  exact h3

lemma wind {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {Φ : ℂ → ℂ} (h : Admissible ε Φ) {r : ℝ} (hr : r ∈ Icc ε 1) :
    ∫ ω in (-π)..π, (ang Φ (circleMap 0 r ω)).im = 2 * π := by
  let c : ℝ → ℝ := fun s => max ε (min s 1)
  have hcm : ∀ s, c s ∈ Icc ε 1 := fun s => ⟨le_max_left _ _, max_le h1 (min_le_right _ _)⟩
  have hcr : ∀ s ∈ Icc ε 1, c s = s := fun s hs => by simp only [c]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let W : ℝ → ℂ := fun s => ∫ ω in (-π)..π, ang Φ (circleMap 0 (c s) ω)
  have hW : Continuous W := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have : Continuous fun q : ℝ × ℝ => circleMap 0 (c q.1) q.2 :=
      circ_cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (c q.1, q.2))
    exact (cont_ang h).comp_continuous this (fun q => mem_ann h0 (hcm _) _)
  have hn : ∀ s, ∃ n : ℤ, W s = n * (2 * π * Complex.I) := fun s =>
    Complex.exp_eq_one_iff.1 (exp_wind h0 h (hcm s))
  choose n hn using hn
  have hnc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun s => ((n s : ℤ) : ℝ)) = fun s => (W s).im / (2 * π) := by
      ext s
      rw [hn s]
      have := pi_pos
      simp
    change Continuous (fun s => ((n s : ℤ) : ℝ))
    rw [this]
    exact (Complex.continuous_im.comp hW).div_const _
  have h1m : (1:ℝ) ∈ Icc ε 1 := ⟨h1, le_rfl⟩
  have hW1 : W 1 = 2 * π * Complex.I := by
    have : ∀ ω : ℝ, ang Φ (circleMap 0 (c 1) ω) = Complex.I := by
      intro ω
      rw [hcr 1 h1m]
      have hd := hasDeriv_circ h0 h h1m ω
      have he : (fun ω => Φ (circleMap 0 1 ω)) = circleMap 0 1 := by
        ext ω; exact h.outer _ (by simp)
      rw [he] at hd
      rw [ang, hd.unique (hasDerivAt_circleMap 0 1 ω), h.outer _ (by simp)]
      have : circleMap 0 1 ω ≠ 0 := by simp [circleMap]
      field_simp
    simp only [W, this, intervalIntegral.integral_const]
    simp; ring
  have hn1 : n r = n 1 := PreconnectedSpace.constant inferInstance hnc
  have hWr : W r = 2 * π * Complex.I := by rw [hn r, hn1, ← hn 1, hW1]
  have hci : Continuous fun ω => ang Φ (circleMap 0 r ω) :=
    (cont_ang h).comp_continuous (continuous_circleMap 0 r) (fun ω => mem_ann h0 hr ω)
  have h3 := Complex.imCLM.intervalIntegral_comp_comm (hci.intervalIntegrable (μ := volume) (-π) π)
  simp only [Complex.imCLM_apply] at h3
  rw [h3]
  have : ∫ ω in (-π)..π, ang Φ (circleMap 0 r ω) = W r := by simp only [W, hcr r hr]
  rw [this, hWr]; simp

/-! ### Area -/

lemma area {ε : ℝ} {Φ : ℂ → ℂ} (h : Admissible ε Φ) :
    ∫ z in annulus ε, |(fderiv ℝ Φ z).det| * (1 / ‖Φ z‖ ^ 2) = 2 * π * Real.log 2 := by
  have := integral_image_eq_integral_abs_det_fderiv_smul volume (closed_ann ε).measurableSet
    (fun z hz => (diff_at h hz).hasFDerivAt.hasFDerivWithinAt) h.bij.injOn (fun w => 1 / ‖w‖ ^ 2)
  simp only [smul_eq_mul] at this
  rw [← this, h.bij.image_eq, polar_rad (by norm_num) (by norm_num) (fun r => 1 / r ^ 2)]
  · congr 1
    rw [show Real.log 2 = Real.log (1 / (1 / 2)) by norm_num, ← integral_inv_of_pos (by norm_num) one_pos]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num)] at hr
    have : r ≠ 0 := by linarith [hr.1]
    simp only; field_simp
  · intro r hr
    have : r ^ 2 ≠ 0 := by have := hr.1; positivity
    exact (continuousAt_const.div (continuousAt_id.pow 2) this).continuousWithinAt

/-! ### The radial map -/

section rad
variable {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {b : ℝ → ℝ} (hb : Continuous b)
  (hpos : ∀ r ∈ Icc ε 1, 0 < b r) (hint : ∫ r in ε..1, b r = Real.log 2)

noncomputable def prim (b : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (1:ℝ)..r, b s

include hb in
lemma prim_deriv (r : ℝ) : HasDerivAt (prim b) (b r) r :=
  intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
    (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt

include hb in
lemma prim_smooth : ContDiff ℝ 1 (prim b) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (prim_deriv hb r).differentiableAt, ?_⟩
  have : deriv (prim b) = b := funext fun r => (prim_deriv hb r).deriv
  rw [this]; exact hb

lemma norm_radial (f : ℝ → ℝ) {z : ℂ} (hz : z ≠ 0) : ‖radial f z‖ = Real.exp (f ‖z‖) := by
  have : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

include h0 in
lemma ann_ne {z : ℂ} (hz : z ∈ annulus ε) : 0 < ‖z‖ := lt_of_lt_of_le h0 hz.1

include hb in
lemma radial_smooth : ContDiffOn ℝ 1 (radial (prim b)) {0}ᶜ := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  have hn : ContDiffAt ℝ 1 (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz0
  have h2 : ContDiffAt ℝ 1 (fun z : ℂ => Real.exp (prim b ‖z‖) / ‖z‖) z :=
    ((prim_smooth hb).contDiffAt.comp z hn).exp.div hn (norm_ne_zero_iff.2 hz0)
  have h3 : ContDiffAt ℝ 1 (fun z : ℂ => ((Real.exp (prim b ‖z‖) / ‖z‖ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z h2
  exact (h3.mul contDiffAt_id).contDiffWithinAt

include hb in
lemma radial_D {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (radial (prim b)) z z = ((‖z‖ * b ‖z‖ : ℝ) : ℂ) * radial (prim b) z ∧
    fderiv ℝ (radial (prim b)) z (z * Complex.I) = radial (prim b) z * Complex.I := by
  have hd : HasFDerivAt (radial (prim b)) (fderiv ℝ (radial (prim b)) z) z :=
    (((radial_smooth hb).contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  constructor
  · have c1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (1:ℝ))).mul_const z
    have h2 := HasFDerivAt.comp_hasDerivAt (1:ℝ) (f := fun t : ℝ => (t : ℂ) * z) (by simpa using hd) c1
    have c2 : HasDerivAt (fun t : ℝ => ((Real.exp (prim b (t * ‖z‖)) / ‖z‖ : ℝ) : ℂ) * z)
        (((Real.exp (prim b ‖z‖) * (b ‖z‖ * ‖z‖) / ‖z‖ : ℝ) : ℂ) * z) 1 := by
      have d1 : HasDerivAt (fun t : ℝ => t * ‖z‖) ‖z‖ 1 := by simpa using (hasDerivAt_id (1:ℝ)).mul_const ‖z‖
      have d2 : HasDerivAt (fun t : ℝ => prim b (t * ‖z‖)) (b ‖z‖ * ‖z‖) 1 := by
        have := HasDerivAt.comp (1:ℝ) (h := fun t : ℝ => t * ‖z‖) (prim_deriv hb (1 * ‖z‖)) d1
        simpa [Function.comp_def] using this
      have d3 := (d2.exp.div_const ‖z‖).ofReal_comp.mul_const z
      simpa using d3
    have he : (fun t : ℝ => ((Real.exp (prim b (t * ‖z‖)) / ‖z‖ : ℝ) : ℂ) * z) =ᶠ[nhds 1]
        (radial (prim b) ∘ fun t : ℝ => (t : ℂ) * z) := by
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
      simp only [Function.comp, radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have h5 : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      push_cast; field_simp
    rw [h2.unique (c2.congr_of_eventuallyEq he.symm), radial]
    push_cast; ring
  · have c1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * z) (z * Complex.I) 0 := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const Complex.I).cexp).mul_const z
      simpa [mul_comm] using this
    have h2 := HasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun t : ℝ => Complex.exp (t * Complex.I) * z)
      (by simpa using hd) c1
    have c2 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * radial (prim b) z)
        (radial (prim b) z * Complex.I) 0 := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const Complex.I).cexp).mul_const (radial (prim b) z)
      simpa [mul_comm] using this
    have he : (radial (prim b) ∘ fun t : ℝ => Complex.exp (t * Complex.I) * z) =
        (fun t : ℝ => Complex.exp (t * Complex.I) * radial (prim b) z) := by
      ext t
      simp only [Function.comp, radial, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; ring
    rw [he] at h2
    exact h2.unique c2

include hb in
lemma radial_det {z : ℂ} (hz : z ≠ 0) : ‖z‖ ^ 2 * (fderiv ℝ (radial (prim b)) z).det =
    ‖z‖ * b ‖z‖ * ‖radial (prim b) z‖ ^ 2 := by
  rw [det_z, (radial_D hb hz).1, (radial_D hb hz).2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

include hb in
lemma radial_aniso {z : ℂ} (hz : z ≠ 0) (hbz : 0 < b ‖z‖) :
    anisotropy (radial (prim b)) z = ‖z‖ * b ‖z‖ + 1 / (‖z‖ * b ‖z‖) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw : 0 < ‖radial (prim b) z‖ := by rw [norm_radial _ hz]; exact Real.exp_pos _
  have h1 := radial_det hb hz
  have h2 := tr_z (fderiv ℝ (radial (prim b)) z) z
  rw [(radial_D hb hz).1, (radial_D hb hz).2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_of_nonneg (by positivity)] at h2
  have hdet : 0 < (fderiv ℝ (radial (prim b)) z).det := by
    have : 0 < ‖z‖ ^ 2 * (fderiv ℝ (radial (prim b)) z).det := by rw [h1]; positivity
    exact pos_of_mul_pos_right this (by positivity) 
  rw [anisotropy, abs_of_pos hdet, div_eq_iff hdet.ne']
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  rw [h2, mul_left_comm, h1]
  field_simp

include h0 h1 hb hpos hint in
lemma radial_adm : Admissible ε (radial (prim b)) := by
  have hne : ∀ z ∈ annulus ε, z ≠ 0 := fun z hz => norm_pos_iff.1 (ann_ne h0 hz)
  have hmono : StrictMonoOn (prim b) (Icc ε 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (prim_smooth hb).continuous.continuousOn
    intro r hr
    rw [interior_Icc] at hr
    rw [(prim_deriv hb r).deriv]
    exact hpos r ⟨hr.1.le, hr.2.le⟩
  have p1 : prim b 1 = 0 := intervalIntegral.integral_same
  have pe : prim b ε = -Real.log 2 := by rw [prim, intervalIntegral.integral_symm, hint]
  have ee : Real.exp (prim b ε) = 1 / 2 := by rw [pe, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hnorm : ∀ z ∈ annulus ε, ‖radial (prim b) z‖ = Real.exp (prim b ‖z‖) := fun z hz => norm_radial _ (hne z hz)
  have hpre : ∀ w : ℂ, ∀ r ∈ Icc ε 1, Real.exp (prim b r) = ‖w‖ → ∃ z : ℂ, ‖z‖ = r ∧ radial (prim b) z = w := by
    intro w r hr hrw
    have hw : 0 < ‖w‖ := by rw [← hrw]; exact Real.exp_pos _
    have hr0 : 0 < r := by linarith [hr.1]
    have hz : ‖((r / ‖w‖ : ℝ) : ℂ) * w‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
    refine ⟨((r / ‖w‖ : ℝ) : ℂ) * w, hz, ?_⟩
    rw [radial, hz, hrw]
    have h5 : (‖w‖:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have h6 : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast; field_simp
  refine ⟨⟨{0}ᶜ, isOpen_compl_singleton, fun z hz => hne z hz, radial_smooth hb⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz h
    have := radial_det hb (hne z hz)
    rw [h, mul_zero, hnorm z hz] at this
    have h3 := hpos ‖z‖ hz
    have h4 := ann_ne h0 hz
    have : 0 < ‖z‖ * b ‖z‖ * Real.exp (prim b ‖z‖) ^ 2 := by positivity
    linarith
  · intro z hz
    change _ ≤ _ ∧ _ ≤ _
    rw [hnorm z hz]
    constructor
    · rw [← ee]; exact Real.exp_le_exp.2 (hmono.monotoneOn ⟨le_rfl, h1⟩ hz hz.1)
    · rw [← Real.exp_zero, ← p1]; exact Real.exp_le_exp.2 (hmono.monotoneOn hz ⟨h1, le_rfl⟩ hz.2)
  · intro z hz w hw h
    have h3 : ‖z‖ = ‖w‖ := by
      have := congrArg norm h
      rw [hnorm z hz, hnorm w hw] at this
      exact hmono.injOn hz hw (Real.exp_injective this)
    rw [radial, radial, h3] at h
    refine mul_left_cancel₀ ?_ h
    have := ann_ne h0 hw
    exact_mod_cast (by positivity : Real.exp (prim b ‖w‖) / ‖w‖ ≠ 0)
  · intro w hw
    have hc : ContinuousOn (fun r => Real.exp (prim b r)) (Icc ε 1) := (prim_smooth hb).continuous.rexp.continuousOn
    obtain ⟨r, hr, hrw⟩ := intermediate_value_Icc h1 hc
      (show ‖w‖ ∈ _ by rw [ee, p1, Real.exp_zero]; exact hw)
    obtain ⟨z, hz, hzw⟩ := hpre w r hr hrw
    exact ⟨z, by change _ ≤ _ ∧ _ ≤ _; rw [hz]; exact hr, hzw⟩
  · intro z hz
    rw [radial, hz, p1]; simp
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ = ε := hz
      change ‖_‖ = _
      rw [norm_radial _ (norm_pos_iff.1 (by rw [hz']; exact h0)), hz', ee]
    · intro hw
      obtain ⟨z, hz, hzw⟩ := hpre w ε ⟨le_rfl, h1⟩ (by rw [ee]; exact hw.symm)
      exact ⟨z, hz, hzw⟩

end rad

lemma cont_aniso {ε p : ℝ} (hp : 1 ≤ p) {Φ : ℂ → ℂ} (h : Admissible ε Φ) :
    ContinuousOn (fun z => anisotropy Φ z ^ p) (annulus ε) := by
  have hc := cont_fderiv h
  have hdet : ContinuousOn (fun z => (fderiv ℝ Φ z).det) (annulus ε) := by
    have : Continuous fun D : ℂ →L[ℝ] ℂ => D.det := by simp only [det_eq]; fun_prop
    exact this.comp_continuousOn hc
  have h1 : ContinuousOn (anisotropy Φ) (annulus ε) := by
    apply ContinuousOn.div
    · exact ((hc.clm_apply continuousOn_const).norm.pow 2).add ((hc.clm_apply continuousOn_const).norm.pow 2)
    · exact hdet.abs
    · exact fun z hz => abs_ne_zero.2 (h.det_ne z hz)
  exact h1.rpow_const fun z _ => Or.inr (by linarith)

lemma bern {p S T : ℝ} (hp : 1 ≤ p) (hS : 0 < S) (hT : 0 ≤ T) : S ^ p + p * S ^ (p - 1) * (T - S) ≤ T ^ p := by
  have h := one_add_mul_self_le_rpow_one_add (s := (T - S) / S)
    (by rw [le_div_iff₀ hS]; linarith) hp
  have e : 1 + (T - S) / S = T / S := by field_simp; ring
  rw [e, Real.div_rpow hT hS.le, le_div_iff₀ (Real.rpow_pos_of_pos hS p)] at h
  have e2 : S ^ p = S ^ (p - 1) * S := by rw [← Real.rpow_add_one hS.ne']; congr 1; ring
  calc _ = (1 + p * ((T - S) / S)) * S ^ p := by rw [e2]; field_simp
    _ ≤ _ := h

end Cloak2109

open Cloak2109 Set MeasureTheory OMA.S_arxiv_2109_02397_c2 Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_02397_c2.main := by
  intro ε p h0 h2 hp
  have h1 : ε ≤ 1 := by linarith
  obtain ⟨C, b, hC, hb, hint, hprof⟩ := exists_profile h0 h2 hp
  have hadm := radial_adm h0 h1 hb (fun r hr => (hprof r hr).1) hint
  refine ⟨prim b, hadm, fun Φ h => ?_⟩
  have hne : ∀ z ∈ annulus ε, z ≠ 0 := fun z hz => norm_pos_iff.1 (ann_ne h0 hz)
  have hbr : ContinuousOn (fun r => b r / r) (Icc ε 1) :=
    hb.continuousOn.div continuousOn_id (fun r hr => by have := hr.1; exact (by linarith : 0 < r).ne')
  have hbz : ContinuousOn (fun z : ℂ => b ‖z‖ / ‖z‖) (annulus ε) :=
    hbr.comp continuous_norm.continuousOn (fun z hz => hz)
  have cdet : ContinuousOn (fun z => |(fderiv ℝ Φ z).det| * (1 / ‖Φ z‖ ^ 2)) (annulus ε) := by
    have : Continuous fun D : ℂ →L[ℝ] ℂ => D.det := by simp only [det_eq]; fun_prop
    refine (this.comp_continuousOn (cont_fderiv h)).abs.mul (continuousOn_const.div ?_ ?_)
    · exact ContinuousOn.pow (ContinuousOn.norm fun z hz => (diff_at h hz).continuousAt.continuousWithinAt) 2
    · exact fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.2 (ne_zero' h hz))
  have cang : ContinuousOn (fun z => b ‖z‖ / ‖z‖ * (ang Φ z).im) (annulus ε) :=
    hbz.mul (Complex.continuous_im.comp_continuousOn (cont_ang h))
  have crad := cont_aniso hp hadm
  have ii : ∀ F : ℂ → ℝ, ContinuousOn F (annulus ε) → IntegrableOn F (annulus ε) :=
    fun F hF => hF.integrableOn_compact (compact_ann ε)
  have I1 : ∫ z in annulus ε, b ‖z‖ / ‖z‖ * (ang Φ z).im = 2 * π * Real.log 2 := by
    rw [polar h0 h1 _ cang, ← hint, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le h1] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    simp only [norm_circleMap_zero, abs_of_pos hr0]
    rw [intervalIntegral.integral_const_mul, wind h0 h1 h hr]
    field_simp
  have I2 : ∫ z in annulus ε, b ‖z‖ / ‖z‖ = 2 * π * Real.log 2 := by
    rw [polar_rad h0 h1 _ hbr, ← hint]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le h1] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    simp only; field_simp
  have I3 := area h
  let G : ℂ → ℝ := fun z => anisotropy (radial (prim b)) z ^ p + p * C * (2 * (b ‖z‖ / ‖z‖ * (ang Φ z).im) -
    |(fderiv ℝ Φ z).det| * (1 / ‖Φ z‖ ^ 2) - b ‖z‖ / ‖z‖)
  have cE : ContinuousOn (fun z => p * C * (2 * (b ‖z‖ / ‖z‖ * (ang Φ z).im) -
    |(fderiv ℝ Φ z).det| * (1 / ‖Φ z‖ ^ 2) - b ‖z‖ / ‖z‖)) (annulus ε) :=
    continuousOn_const.mul (((continuousOn_const.mul cang).sub cdet).sub hbz)
  have hG : ∫ z in annulus ε, G z = energy p ε (radial (prim b)) := by
    have cang2 : ContinuousOn (fun z => 2 * (b ‖z‖ / ‖z‖ * (ang Φ z).im)) (annulus ε) := continuousOn_const.mul cang
    have cs : ContinuousOn (fun z => 2 * (b ‖z‖ / ‖z‖ * (ang Φ z).im) -
      |(fderiv ℝ Φ z).det| * (1 / ‖Φ z‖ ^ 2)) (annulus ε) := cang2.sub cdet
    simp only [G]
    rw [integral_add (ii _ crad) (ii _ cE), integral_const_mul, integral_sub (ii _ cs) (ii _ hbz),
      integral_sub (ii _ cang2) (ii _ cdet), integral_const_mul, I1, I2, I3, energy]
    ring
  rw [← hG, energy]
  apply setIntegral_mono_on (ii _ (crad.add cE)) (ii _ (cont_aniso hp h)) (closed_ann ε).measurableSet
  intro z hz
  have hr := ann_ne h0 hz
  obtain ⟨q1, q2, q3⟩ := hprof ‖z‖ hz
  set r := ‖z‖
  set a := r * b r with ha
  have ha0 : 0 < a := by positivity
  have pt := pointwise Φ z (hne z hz) (ne_zero' h hz) (h.det_ne z hz) ha0 q2
  have hT : 0 ≤ anisotropy Φ z := by unfold anisotropy; positivity
  have hS : 0 < a + 1 / a := by positivity
  have B := bern hp hS hT
  have hSp : 0 < (a + 1 / a) ^ (p - 1) := Real.rpow_pos_of_pos hS _
  have B2 : p * (a + 1 / a) ^ (p - 1) * ((1 - a ^ 2) * (2 * (ang Φ z).im / a -
      r ^ 2 * |(fderiv ℝ Φ z).det| / ‖Φ z‖ ^ 2 / a ^ 2 - 1 / a)) ≤
      p * (a + 1 / a) ^ (p - 1) * (anisotropy Φ z - (a + 1 / a)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q4 : (a + 1 / a) ^ (p - 1) * (1 - a ^ 2) = C / r ^ 2 * a ^ 2 := by rw [← q3]; field_simp
  have hw := norm_pos_iff.2 (ne_zero' h hz)
  have e : p * (a + 1 / a) ^ (p - 1) * ((1 - a ^ 2) * (2 * (ang Φ z).im / a -
      r ^ 2 * |(fderiv ℝ Φ z).det| / ‖Φ z‖ ^ 2 / a ^ 2 - 1 / a)) =
      p * C * (2 * (b r / r * (ang Φ z).im) - |(fderiv ℝ Φ z).det| * (1 / ‖Φ z‖ ^ 2) - b r / r) := by
    calc _ = p * ((a + 1 / a) ^ (p - 1) * (1 - a ^ 2)) * (2 * (ang Φ z).im / a -
      r ^ 2 * |(fderiv ℝ Φ z).det| / ‖Φ z‖ ^ 2 / a ^ 2 - 1 / a) := by ring
      _ = _ := by
        rw [q4, ha]
        have := hr.ne'
        have := q1.ne'
        field_simp
  change anisotropy (radial (prim b)) z ^ p + p * C * (2 * (b r / r * (ang Φ z).im) -
    |(fderiv ℝ Φ z).det| * (1 / ‖Φ z‖ ^ 2) - b r / r) ≤ anisotropy Φ z ^ p
  rw [radial_aniso hb (hne z hz) q1, ← e]
  linarith
