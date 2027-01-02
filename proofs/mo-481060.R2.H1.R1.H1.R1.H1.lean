import OMAReductions.R_mo_481060_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proves R1.H1: joint measurability of the point-in-k-gon event via
-- the exact half-plane polytope and rational boundary characterization.

noncomputable section
open scoped Classical BigOperators ENNReal Topology
open OMA.S_mo_481060 MeasureTheory Set Filter

namespace OMA.P_mo_481060_R2_H1_R1_H1_R1_H1

private def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma norm_pt (a : Angle) : ‖pt a‖ = 1 := by
  unfold pt
  exact Circle.norm_coe _

private lemma norm_sq_pt (a : Angle) : (pt a).re ^ 2 + (pt a).im ^ 2 = 1 := by
  have h := norm_pt a
  have h2 : ‖pt a‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  linarith

private lemma det2_self (u : ℂ) : det2 u u = 0 := by
  unfold det2; ring

private lemma det2_smul_right (u v : ℂ) (t : ℝ) : det2 u (t • v) = t * det2 u v := by
  unfold det2
  simp [Complex.real_smul]
  ring

private lemma det2_add_right (u v w : ℂ) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2; simp; ring

private lemma det2_eq_zero_iff {u v : ℂ} (hu : u ≠ 0) :
    det2 u v = 0 ↔ ∃ t : ℝ, v = t • u := by
  constructor
  · intro h
    have hns : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
      intro h0
      apply hu
      apply Complex.ext
      · simp only [Complex.zero_re]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
      · simp only [Complex.zero_im]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    refine ⟨(u.re * v.re + u.im * v.im) / (u.re ^ 2 + u.im ^ 2), ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      unfold det2 at h
      field_simp [hns]
      linear_combination -u.im * h
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      unfold det2 at h
      field_simp [hns]
      linear_combination u.re * h
  · rintro ⟨t, rfl⟩
    rw [det2_smul_right, det2_self, mul_zero]

private lemma norm_sq_affine_on_circle {a b : ℂ} (ha : a.re ^ 2 + a.im ^ 2 = 1)
    (hb : b.re ^ 2 + b.im ^ 2 = 1) (t : ℝ) :
    ‖(1 - t) • a + t • b‖ ^ 2 = 1 - t * (1 - t) * ‖b - a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  linear_combination (1 - t) * ha + t * hb

private lemma mem_chord_iff_det2 {a b : Angle} (hab : pt a ≠ pt b) {w : ℂ} (hw : w ∈ disk) :
    w ∈ chord a b ↔ det2 (pt b - pt a) (w - pt a) = 0 := by
  have hba : pt b - pt a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hba_pos : 0 < ‖pt b - pt a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hba)
  constructor
  · intro hmem
    rw [chord, segment_eq_image] at hmem
    rcases hmem with ⟨t, _, rfl⟩
    have hsub : ((1 - t) • pt a + t • pt b) - pt a = t • (pt b - pt a) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hsub, det2_smul_right, det2_self, mul_zero]
  · intro hdet
    obtain ⟨t, ht⟩ := (det2_eq_zero_iff hba).mp hdet
    have hw_eq : w = (1 - t) • pt a + t • pt b := by
      have := eq_add_of_sub_eq ht
      rw [smul_sub] at this
      rw [sub_smul, one_smul]
      abel_nf at this ⊢
      exact this
    have hw_norm : ‖w‖ ≤ 1 := by simpa [disk, Metric.mem_closedBall, dist_zero_right] using hw
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [hw_eq, norm_sq_affine_on_circle (norm_sq_pt a) (norm_sq_pt b)] at hsq
    have ht01 : 0 ≤ t * (1 - t) := by nlinarith
    have ht0 : 0 ≤ t := by nlinarith
    have ht1 : t ≤ 1 := by nlinarith
    rw [chord, segment_eq_image]
    exact ⟨t, ⟨ht0, ht1⟩, hw_eq.symm⟩

private lemma chord_eq_singleton_of_eq {a b : Angle} (hab : pt a = pt b) :
    chord a b = {pt a} := by
  rw [chord, hab, segment_same]

private def chordDet {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n) (w : ℂ) : ℝ :=
  det2 (pt (c i).2 - pt (c i).1) (w - pt (c i).1)

private lemma chordDet_continuous {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n) :
    Continuous (chordDet c i) := by
  unfold chordDet det2
  fun_prop

private lemma chordDet_joint_continuous {n : ℕ} (i : Fin n) :
    Continuous (fun p : (Fin n → Angle × Angle) × ℂ => chordDet p.1 i p.2) := by
  unfold chordDet det2 pt
  have h1 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ =>
      (AddCircle.toCircle (p.1 i).1 : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_fst.comp ((continuous_apply i).comp continuous_fst)))
  have h2 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ =>
      (AddCircle.toCircle (p.1 i).2 : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
  have h3 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ => p.2) := continuous_snd
  fun_prop

private lemma chordDet_affine {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n)
    (a b : ℝ) (hab : a + b = 1) (u v : ℂ) :
    chordDet c i (a • u + b • v) = a * chordDet c i u + b * chordDet c i v := by
  unfold chordDet det2
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have h1 : a * u.re + b * v.re - (pt (c i).1).re =
      a * (u.re - (pt (c i).1).re) + b * (v.re - (pt (c i).1).re) := by
    linear_combination (pt (c i).1).re * hab
  have h2 : a * u.im + b * v.im - (pt (c i).1).im =
      a * (u.im - (pt (c i).1).im) + b * (v.im - (pt (c i).1).im) := by
    linear_combination (pt (c i).1).im * hab
  rw [h1, h2]
  ring

private def polyOpen {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) : Set ℂ :=
  {w : ℂ | ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → 0 < chordDet c i z * chordDet c i w}

private def polyClosed {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) : Set ℂ :=
  {w : ℂ | ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → 0 ≤ chordDet c i z * chordDet c i w}

private lemma isOpen_polyOpen {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    IsOpen (polyOpen c z) := by
  have heq : polyOpen c z = ⋂ i : Fin n,
      {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 < chordDet c i z * chordDet c i w} := by
    ext w; simp [polyOpen]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : pt (c i).1 ≠ pt (c i).2
  · have heq2 : {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 < chordDet c i z * chordDet c i w} =
        {w : ℂ | 0 < chordDet c i z * chordDet c i w} := by ext w; simp [h]
    rw [heq2]
    exact isOpen_lt continuous_const (continuous_const.mul (chordDet_continuous c i))
  · have heq2 : {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 < chordDet c i z * chordDet c i w} = Set.univ := by
      ext w; simp [h]
    rw [heq2]
    exact isOpen_univ

private lemma isClosed_polyClosed {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    IsClosed (polyClosed c z) := by
  have heq : polyClosed c z = ⋂ i : Fin n,
      {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 ≤ chordDet c i z * chordDet c i w} := by
    ext w; simp [polyClosed]
  rw [heq]
  refine isClosed_iInter fun i => ?_
  by_cases h : pt (c i).1 ≠ pt (c i).2
  · have heq2 : {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 ≤ chordDet c i z * chordDet c i w} =
        {w : ℂ | 0 ≤ chordDet c i z * chordDet c i w} := by ext w; simp [h]
    rw [heq2]
    exact isClosed_le continuous_const (continuous_const.mul (chordDet_continuous c i))
  · have heq2 : {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 ≤ chordDet c i z * chordDet c i w} = Set.univ := by
      ext w; simp [h]
    rw [heq2]
    exact isClosed_univ

private lemma convex_polyOpen {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    Convex ℝ (polyOpen c z) := by
  intro u hu v hv a b ha hb hab i hne
  rw [chordDet_affine c i a b hab u v, mul_add, ← mul_assoc, ← mul_assoc]
  have hu' := hu i hne
  have hv' := hv i hne
  have h1 : 0 ≤ a * (chordDet c i z * chordDet c i u) := mul_nonneg ha hu'.le
  have h2 : 0 ≤ b * (chordDet c i z * chordDet c i v) := mul_nonneg hb hv'.le
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have : 0 < a * (chordDet c i z * chordDet c i u) := mul_pos ha' hu'
    linarith

private lemma convex_polyClosed {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    Convex ℝ (polyClosed c z) := by
  intro u hu v hv a b ha hb hab i hne
  rw [chordDet_affine c i a b hab u v]
  have hr : chordDet c i z * (a * chordDet c i u + b * chordDet c i v) =
      a * (chordDet c i z * chordDet c i u) + b * (chordDet c i z * chordDet c i v) := by ring
  rw [hr]
  exact add_nonneg (mul_nonneg ha (hu i hne)) (mul_nonneg hb (hv i hne))

private lemma closure_polyOpen_eq {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    (hz : z ∈ polyOpen c z) :
    closure (polyOpen c z) = polyClosed c z := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun w hw i hne => (hw i hne).le) (isClosed_polyClosed c z)
  · intro w hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (‖z - w‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - t) • w + t • z, ?_, ?_⟩
    · intro i hne
      rw [chordDet_affine c i (1 - t) t (by ring) w z, mul_add, ← mul_assoc, ← mul_assoc]
      have h1 : 0 ≤ (1 - t) * (chordDet c i z * chordDet c i w) :=
        mul_nonneg (by linarith) (hw i hne)
      have h2 : 0 < t * (chordDet c i z * chordDet c i z) := mul_pos ht0 (hz i hne)
      linarith
    · rw [Complex.dist_eq]
      have hsub : w - ((1 - t) • w + t • z) = -(t • (z - w)) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
      have ht_le : t ≤ ε / (2 * (‖z - w‖ + 1)) := min_le_right _ _
      have hpos : 0 < ‖z - w‖ + 1 := by positivity
      calc
        t * ‖z - w‖ ≤ (ε / (2 * (‖z - w‖ + 1))) * ‖z - w‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < (ε / (2 * (‖z - w‖ + 1))) * (2 * (‖z - w‖ + 1)) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          linarith [norm_nonneg (z - w)]
        _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma mem_polyOpen_self_iff {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    z ∈ polyOpen c z ↔ ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → chordDet c i z ≠ 0 := by
  constructor
  · intro h i hne h0
    have := h i hne
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  · intro h i hne
    exact mul_self_pos.mpr (h i hne)

private lemma ball_inter_polyOpen_subset_region {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    Metric.ball (0 : ℂ) 1 ∩ polyOpen c z ⊆ region c := by
  rintro w ⟨hw_ball, hw_poly⟩
  refine ⟨Metric.ball_subset_closedBall hw_ball, ?_⟩
  simp only [chordUnion, mem_iUnion, not_exists]
  intro i hmem
  by_cases hne : pt (c i).1 = pt (c i).2
  · rw [chord_eq_singleton_of_eq hne, mem_singleton_iff] at hmem
    have h1 : ‖w‖ = 1 := by rw [hmem]; exact norm_pt _
    have h2 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    linarith
  · have hdet : chordDet c i w = 0 :=
      (mem_chord_iff_det2 hne (Metric.ball_subset_closedBall hw_ball)).mp hmem
    have hpos := hw_poly i hne
    rw [hdet, mul_zero] at hpos
    exact lt_irrefl 0 hpos

private lemma connectedComponentIn_subset_polyOpen {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    (hz_reg : z ∈ region c) (hz_self : z ∈ polyOpen c z) :
    connectedComponentIn (region c) z ⊆ polyOpen c z := by
  intro w hw i hne
  have hcont : ContinuousOn (fun y : ℂ => chordDet c i z * chordDet c i y)
      (connectedComponentIn (region c) z) :=
    (continuous_const.mul (chordDet_continuous c i)).continuousOn
  have hconn : IsPreconnected ((fun y : ℂ => chordDet c i z * chordDet c i y) ''
      connectedComponentIn (region c) z) :=
    isPreconnected_connectedComponentIn.image _ hcont
  have hz_mem : chordDet c i z * chordDet c i z ∈
      (fun y : ℂ => chordDet c i z * chordDet c i y) '' connectedComponentIn (region c) z :=
    ⟨z, mem_connectedComponentIn hz_reg, rfl⟩
  have hw_mem : chordDet c i z * chordDet c i w ∈
      (fun y : ℂ => chordDet c i z * chordDet c i y) '' connectedComponentIn (region c) z :=
    ⟨w, hw, rfl⟩
  have hne0 : (0 : ℝ) ∉ (fun y : ℂ => chordDet c i z * chordDet c i y) ''
      connectedComponentIn (region c) z := by
    rintro ⟨y, hy, hy0⟩
    have hy_reg : y ∈ region c := connectedComponentIn_subset _ _ hy
    have hz_ne : chordDet c i z ≠ 0 := (mem_polyOpen_self_iff c z).mp hz_self i hne
    have hy_det : chordDet c i y = 0 := (mul_eq_zero.mp hy0).resolve_left hz_ne
    have hy_chord : y ∈ chordOf c i := (mem_chord_iff_det2 hne hy_reg.1).mpr hy_det
    exact hy_reg.2 (mem_iUnion.mpr ⟨i, hy_chord⟩)
  by_contra hle
  push_neg at hle
  have h0_in : (0 : ℝ) ∈ Set.Icc (chordDet c i z * chordDet c i w)
      (chordDet c i z * chordDet c i z) := ⟨hle, (hz_self i hne).le⟩
  exact hne0 (hconn.Icc_subset hw_mem hz_mem h0_in)

private lemma exists_inner_face_iff {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    (∃ F : Face c, z ∈ F.val ∧ IsInner F) ↔
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      (∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → chordDet c i z ≠ 0) ∧
      polyClosed c z ⊆ Metric.ball (0 : ℂ) 1 := by
  constructor
  · rintro ⟨F, hzF, hInner⟩
    obtain ⟨x, hx, heq⟩ := F.property
    have hF_eq : F.val = connectedComponentIn (region c) z := by
      rw [heq] at hzF ⊢
      exact connectedComponentIn_eq hzF
    have hz_reg : z ∈ region c := by
      rw [hF_eq] at hzF
      exact connectedComponentIn_subset _ _ hzF
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      have h1 : ‖z‖ ≤ 1 := by simpa [disk, Metric.mem_closedBall, dist_zero_right] using hz_reg.1
      have h2 : z ∉ Metric.sphere (0 : ℂ) 1 := Set.disjoint_left.mp hInner (subset_closure hzF)
      have h3 : ‖z‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h2
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne h1 h3
    have hz_det : ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → chordDet c i z ≠ 0 := by
      intro i hne h0
      have : z ∈ chordOf c i := (mem_chord_iff_det2 hne hz_reg.1).mpr h0
      exact hz_reg.2 (mem_iUnion.mpr ⟨i, this⟩)
    have hz_self : z ∈ polyOpen c z := (mem_polyOpen_self_iff c z).mpr hz_det
    have hsub_F : Metric.ball (0 : ℂ) 1 ∩ polyOpen c z ⊆ F.val := by
      rw [hF_eq]
      have hconv : Convex ℝ (Metric.ball (0 : ℂ) 1 ∩ polyOpen c z) :=
        (convex_ball (0 : ℂ) 1).inter (convex_polyOpen c z)
      exact hconv.isPreconnected.subset_connectedComponentIn ⟨hz_ball, hz_self⟩
        (ball_inter_polyOpen_subset_region c z)
    refine ⟨hz_ball, hz_det, ?_⟩
    intro w hw
    by_contra hnot
    have hw_ge : 1 ≤ ‖w‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hnot
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    let f : ℝ → ℝ := fun t => ‖(1 - t) • z + t • w‖
    have hf_cont : Continuous f := by
      unfold f; fun_prop
    have hS_nonempty : ({t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t}).Nonempty :=
      ⟨1, ⟨by norm_num, le_rfl⟩, by simp [f, hw_ge]⟩
    have hS_bdd : BddBelow {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t} :=
      ⟨0, fun t ht => ht.1.1⟩
    let t0 : ℝ := sInf {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t}
    have ht0_mem : t0 ∈ {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t} := by
      have hclosed : IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t} :=
        isClosed_Icc.inter (isClosed_le continuous_const hf_cont)
      exact hclosed.csInf_mem hS_nonempty hS_bdd
    have ht0_pos : 0 < t0 := by
      rcases ht0_mem.1.1.eq_or_lt with h0 | hpos
      · exfalso
        have : 1 ≤ f 0 := h0 ▸ ht0_mem.2
        simp [f] at this
        linarith
      · exact hpos
    have hlt_before : ∀ t ∈ Set.Ico (0 : ℝ) t0, f t < 1 := by
      intro t ht
      by_contra hge
      push_neg at hge
      have hmem : t ∈ {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f s} :=
        ⟨⟨ht.1, ht.2.le.trans ht0_mem.1.2⟩, hge⟩
      have := csInf_le hS_bdd hmem
      linarith [ht.2]
    have ht0_eq : f t0 = 1 := by
      apply le_antisymm _ ht0_mem.2
      have htend : Tendsto (fun k : ℕ => f (t0 * (1 - 1 / ((k : ℝ) + 2)))) atTop (𝓝 (f t0)) := by
        refine (hf_cont.tendsto t0).comp ?_
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h0.congr fun k => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
        simpa using (tendsto_const_nhds (x := t0)).mul h2
      refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have ht_in : t0 * (1 - 1 / ((k : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) t0 :=
        ⟨by nlinarith, by nlinarith⟩
      exact (hlt_before _ ht_in).le
    let v : ℂ := (1 - t0) • z + t0 • w
    have hv_sphere : v ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, v, f] using ht0_eq
    have hv_clos : v ∈ closure F.val := by
      have hseq : ∀ k : ℕ, ((1 - t0 * (1 - 1 / ((k : ℝ) + 2))) • z +
          (t0 * (1 - 1 / ((k : ℝ) + 2))) • w) ∈ F.val := by
        intro k
        set tk := t0 * (1 - 1 / ((k : ℝ) + 2))
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        have hk1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have htk_in : tk ∈ Set.Ico (0 : ℝ) t0 := ⟨by nlinarith, by nlinarith⟩
        have htk_lt1 : tk < 1 := lt_of_lt_of_le htk_in.2 ht0_mem.1.2
        apply hsub_F
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball, dist_zero_right, f] using hlt_before tk htk_in
        · intro i hne
          rw [chordDet_affine c i (1 - tk) tk (by ring) z w, mul_add, ← mul_assoc, ← mul_assoc]
          have h1 : 0 < (1 - tk) * (chordDet c i z * chordDet c i z) :=
            mul_pos (by linarith) (hz_self i hne)
          have h2 : 0 ≤ tk * (chordDet c i z * chordDet c i w) :=
            mul_nonneg htk_in.1 (hw i hne)
          linarith
      have htend : Tendsto (fun k : ℕ => (1 - t0 * (1 - 1 / ((k : ℝ) + 2))) • z +
          (t0 * (1 - 1 / ((k : ℝ) + 2))) • w) atTop (𝓝 v) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h0.congr fun k => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have htk : Tendsto (fun k : ℕ => t0 * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 t0) := by
          simpa using (tendsto_const_nhds (x := t0)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        have hcont_seg : Continuous (fun t : ℝ => (1 - t) • z + t • w) := by fun_prop
        exact (hcont_seg.tendsto t0).comp htk
      exact mem_closure_of_tendsto htend (Eventually.of_forall hseq)
    exact Set.disjoint_left.mp hInner hv_clos hv_sphere
  · rintro ⟨hz_ball, hz_det, hpoly_sub⟩
    have hz_self : z ∈ polyOpen c z := (mem_polyOpen_self_iff c z).mpr hz_det
    have hopen_sub : polyOpen c z ⊆ Metric.ball (0 : ℂ) 1 :=
      (subset_closure.trans (by rw [closure_polyOpen_eq hz_self])).trans hpoly_sub
    have hopen_reg : polyOpen c z ⊆ region c := by
      intro w hw
      exact ball_inter_polyOpen_subset_region c z ⟨hopen_sub hw, hw⟩
    have hz_reg : z ∈ region c := hopen_reg hz_self
    have hcomp_eq : connectedComponentIn (region c) z = polyOpen c z := by
      apply Set.Subset.antisymm
      · exact connectedComponentIn_subset_polyOpen hz_reg hz_self
      · exact (convex_polyOpen c z).isPreconnected.subset_connectedComponentIn hz_self hopen_reg
    refine ⟨⟨connectedComponentIn (region c) z, ⟨z, hz_reg, rfl⟩⟩,
      mem_connectedComponentIn hz_reg, ?_⟩
    show Disjoint (closure (connectedComponentIn (region c) z)) (Metric.sphere (0 : ℂ) 1)
    rw [hcomp_eq, closure_polyOpen_eq hz_self]
    rw [Set.disjoint_left]
    intro w hw hws
    have h1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hpoly_sub hw
    have h2 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hws
    linarith

private lemma face_eq_polyOpen_of_inner {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    {F : Face c} (hzF : z ∈ F.val) (hInner : IsInner F) :
    F.val = polyOpen c z ∧ closure F.val = polyClosed c z := by
  have ⟨hz_ball, hz_det, hpoly_sub⟩ := (exists_inner_face_iff c z).mp ⟨F, hzF, hInner⟩
  have hz_self : z ∈ polyOpen c z := (mem_polyOpen_self_iff c z).mpr hz_det
  have hopen_sub : polyOpen c z ⊆ Metric.ball (0 : ℂ) 1 :=
    (subset_closure.trans (by rw [closure_polyOpen_eq hz_self])).trans hpoly_sub
  have hopen_reg : polyOpen c z ⊆ region c := fun w hw =>
    ball_inter_polyOpen_subset_region c z ⟨hopen_sub hw, hw⟩
  obtain ⟨x, _, heq⟩ := F.property
  have hF_eq : F.val = connectedComponentIn (region c) z := by
    rw [heq] at hzF ⊢
    exact connectedComponentIn_eq hzF
  have hz_reg : z ∈ region c := hopen_reg hz_self
  have hcomp_eq : connectedComponentIn (region c) z = polyOpen c z := by
    apply Set.Subset.antisymm
    · exact connectedComponentIn_subset_polyOpen hz_reg hz_self
    · exact (convex_polyOpen c z).isPreconnected.subset_connectedComponentIn hz_self hopen_reg
  refine ⟨hF_eq.trans hcomp_eq, ?_⟩
  rw [hF_eq, hcomp_eq, closure_polyOpen_eq hz_self]

private lemma supportsEdge_iff_rat {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    {F : Face c} (hzF : z ∈ F.val) (hInner : IsInner F) (i : Fin n) :
    supportsEdge c i F.val ↔
      pt (c i).1 ≠ pt (c i).2 ∧
      ∃ s1 s2 : ℚ, s1 < s2 ∧
        ((1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2) ∈ polyClosed c z ∧
        ((1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2) ∈ polyClosed c z := by
  have hclos : closure F.val = polyClosed c z := (face_eq_polyOpen_of_inner hzF hInner).2
  have hsub_ball : polyClosed c z ⊆ Metric.ball (0 : ℂ) 1 :=
    ((exists_inner_face_iff c z).mp ⟨F, hzF, hInner⟩).2.2
  rw [supportsEdge, hclos]
  constructor
  · rintro ⟨x, y, hxy, hseg⟩
    have hx_mem : x ∈ chordOf c i ∩ polyClosed c z := hseg (left_mem_segment ℝ x y)
    have hy_mem : y ∈ chordOf c i ∩ polyClosed c z := hseg (right_mem_segment ℝ x y)
    have hne : pt (c i).1 ≠ pt (c i).2 := by
      intro heq
      have h1 : x ∈ chordOf c i := hx_mem.1
      rw [chordOf, chord_eq_singleton_of_eq heq, mem_singleton_iff] at h1
      have hnorm1 : ‖x‖ = 1 := by rw [h1]; exact norm_pt _
      have hnorm2 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hsub_ball hx_mem.2
      linarith
    refine ⟨hne, ?_⟩
    have hx1 : x ∈ chordOf c i := hx_mem.1
    have hy1 : y ∈ chordOf c i := hy_mem.1
    rw [chordOf, chord, segment_eq_image] at hx1 hy1
    rcases hx1 with ⟨t1, _, ht1⟩
    rcases hy1 with ⟨t2, _, ht2⟩
    have ht_ne : t1 ≠ t2 := by
      intro h; apply hxy; rw [← ht1, ← ht2, h]
    have hbtwn : ∀ a b : ℝ, a < b →
        ((1 - a) • pt (c i).1 + a • pt (c i).2) ∈ polyClosed c z →
        ((1 - b) • pt (c i).1 + b • pt (c i).2) ∈ polyClosed c z →
        ∃ s1 s2 : ℚ, s1 < s2 ∧
          ((1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2) ∈ polyClosed c z ∧
          ((1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2) ∈ polyClosed c z := by
      intro a b hab ha hb
      obtain ⟨s1, hs1a, hs1b⟩ := exists_rat_btwn hab
      obtain ⟨s2, hs2a, hs2b⟩ := exists_rat_btwn hs1b
      refine ⟨s1, s2, Rat.cast_lt.mp hs2a, ?_, ?_⟩
      · have hlam : (s1 - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have heq_pt : (1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2 =
            (1 - (s1 - a) / (b - a)) • ((1 - a) • pt (c i).1 + a • pt (c i).2) +
            ((s1 - a) / (b - a)) • ((1 - b) • pt (c i).1 + b • pt (c i).2) := by
          have hba : b - a ≠ 0 := by linarith
          apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero] <;> field_simp [hba] <;> ring
        rw [heq_pt]
        exact convex_polyClosed c z ha hb (by linarith [hlam.2]) hlam.1 (by ring)
      · have hlam : (s2 - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have heq_pt : (1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2 =
            (1 - (s2 - a) / (b - a)) • ((1 - a) • pt (c i).1 + a • pt (c i).2) +
            ((s2 - a) / (b - a)) • ((1 - b) • pt (c i).1 + b • pt (c i).2) := by
          have hba : b - a ≠ 0 := by linarith
          apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero] <;> field_simp [hba] <;> ring
        rw [heq_pt]
        exact convex_polyClosed c z ha hb (by linarith [hlam.2]) hlam.1 (by ring)
    rw [← ht1] at hx_mem
    rw [← ht2] at hy_mem
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · exact hbtwn t1 t2 hlt hx_mem.2 hy_mem.2
    · exact hbtwn t2 t1 hgt hy_mem.2 hx_mem.2
  · rintro ⟨hne, s1, s2, hs12, h1, h2⟩
    set x : ℂ := (1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2
    set y : ℂ := (1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2
    have hxy : x ≠ y := by
      intro heq
      have hdiff : ((s2 : ℝ) - (s1 : ℝ)) • (pt (c i).2 - pt (c i).1) = 0 := by
        have hsub : y - x = ((s2 : ℝ) - (s1 : ℝ)) • (pt (c i).2 - pt (c i).1) := by
          apply Complex.ext <;> simp only [x, y, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
        rw [← hsub, heq, sub_self]
      rcases smul_eq_zero.mp hdiff with h0 | h0
      · have : (s1 : ℝ) < (s2 : ℝ) := Rat.cast_lt.mpr hs12
        linarith
      · exact hne (sub_eq_zero.mp h0).symm
    have hx_chord : x ∈ chordOf c i := by
      rw [chordOf, mem_chord_iff_det2 hne (Metric.ball_subset_closedBall (hsub_ball h1))]
      have hsub : x - pt (c i).1 = (s1 : ℝ) • (pt (c i).2 - pt (c i).1) := by
        apply Complex.ext <;> simp only [x, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
      rw [hsub, det2_smul_right, det2_self, mul_zero]
    have hy_chord : y ∈ chordOf c i := by
      rw [chordOf, mem_chord_iff_det2 hne (Metric.ball_subset_closedBall (hsub_ball h2))]
      have hsub : y - pt (c i).1 = (s2 : ℝ) • (pt (c i).2 - pt (c i).1) := by
        apply Complex.ext <;> simp only [y, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
      rw [hsub, det2_smul_right, det2_self, mul_zero]
    refine ⟨x, y, hxy, ?_⟩
    exact ((convex_segment (pt (c i).1) (pt (c i).2)).inter (convex_polyClosed c z)).segment_subset
      ⟨hx_chord, h1⟩ ⟨hy_chord, h2⟩

private lemma polyClosed_subset_ball_iff_rat {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    (hz_self : z ∈ polyOpen c z) :
    polyClosed c z ⊆ Metric.ball (0 : ℂ) 1 ↔
      ∃ m : ℕ, ∀ q : ℚ × ℚ, (⟨q.1, q.2⟩ : ℂ) ∈ polyOpen c z →
        ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ 1 - 1 / ((m : ℝ) + 1) := by
  constructor
  · intro hsub
    have hbdd : Bornology.IsBounded (polyClosed c z) :=
      Metric.isBounded_ball.subset hsub
    have hcomp : IsCompact (polyClosed c z) :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_polyClosed c z) hbdd
    have hne : (polyClosed c z).Nonempty :=
      ⟨z, fun i hne => (hz_self i hne).le⟩
    obtain ⟨w0, hw0_mem, hw0_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
    have hw0_lt : ‖w0‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hsub hw0_mem
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 - ‖w0‖ by linarith)
    refine ⟨m, fun q hq => ?_⟩
    have hq_clos : (⟨q.1, q.2⟩ : ℂ) ∈ polyClosed c z := fun i hne => (hq i hne).le
    have hle : ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ ‖w0‖ := hw0_max hq_clos
    linarith
  · rintro ⟨m, hm⟩
    have hsub_open : polyOpen c z ⊆ Metric.closedBall (0 : ℂ) (1 - 1 / ((m : ℝ) + 1)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push_neg at hgt
      let V : Set ℂ := polyOpen c z ∩ {y : ℂ | 1 - 1 / ((m : ℝ) + 1) < ‖y‖}
      have hV_open : IsOpen V := (isOpen_polyOpen c z).inter (isOpen_lt continuous_const continuous_norm)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open w ⟨hw, hgt⟩
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (show w.re - r / 2 < w.re + r / 2 by linarith)
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (show w.im - r / 2 < w.im + r / 2 by linarith)
      have hq_in : (⟨q1, q2⟩ : ℂ) ∈ Metric.ball w r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hre : |((q1 : ℝ) - w.re)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have him : |((q2 : ℝ) - w.im)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hsq : ‖(⟨q1, q2⟩ : ℂ) - w‖ ^ 2 < r ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im]
          have h1 : ((q1 : ℝ) - w.re) ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs ((q1 : ℝ) - w.re)]
          have h2 : ((q2 : ℝ) - w.im) ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs ((q2 : ℝ) - w.im)]
          nlinarith
        nlinarith [norm_nonneg ((⟨q1, q2⟩ : ℂ) - w)]
      have hqV := hball hq_in
      have hq_le := hm (q1, q2) hqV.1
      have hq_gt : 1 - 1 / ((m : ℝ) + 1) < ‖(⟨q1, q2⟩ : ℂ)‖ := hqV.2
      linarith
    have hsub_clos : polyClosed c z ⊆ Metric.closedBall (0 : ℂ) (1 - 1 / ((m : ℝ) + 1)) := by
      rw [← closure_polyOpen_eq hz_self]
      exact closure_minimal hsub_open Metric.isClosed_closedBall
    intro w hw
    have hle : ‖w‖ ≤ 1 - 1 / ((m : ℝ) + 1) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub_clos hw
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖w‖ < 1)


private lemma measurableSet_pt_ne {n : ℕ} (i : Fin n) :
    MeasurableSet {p : (Fin n → Angle × Angle) × ℂ | pt (p.1 i).1 ≠ pt (p.1 i).2} := by
  have h1 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ => pt (p.1 i).1) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_fst.comp ((continuous_apply i).comp continuous_fst)))
  have h2 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ => pt (p.1 i).2) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
  exact (isClosed_eq h1 h2).measurableSet.compl

private lemma measurableSet_mem_polyOpen_const {n : ℕ} (w : ℂ) :
    MeasurableSet {p : (Fin n → Angle × Angle) × ℂ | w ∈ polyOpen p.1 p.2} := by
  have heq : {p : (Fin n → Angle × Angle) × ℂ | w ∈ polyOpen p.1 p.2} =
      ⋂ i : Fin n, ({p | pt (p.1 i).1 ≠ pt (p.1 i).2}ᶜ ∪
        {p | 0 < chordDet p.1 i p.2 * chordDet p.1 i w}) := by
    ext p; simp [polyOpen, imp_iff_not_or]
  rw [heq]
  refine MeasurableSet.iInter fun i => (measurableSet_pt_ne i).compl.union ?_
  have hw_cont : Continuous (fun p : (Fin n → Angle × Angle) × ℂ => chordDet p.1 i w) :=
    (chordDet_joint_continuous i).comp (continuous_fst.prodMk continuous_const)
  exact (isOpen_lt continuous_const ((chordDet_joint_continuous i).mul hw_cont)).measurableSet

private lemma measurableSet_mem_polyClosed_param {n : ℕ} (i : Fin n) (s : ℝ) :
    MeasurableSet {p : (Fin n → Angle × Angle) × ℂ |
      ((1 - s) • pt (p.1 i).1 + s • pt (p.1 i).2) ∈ polyClosed p.1 p.2} := by
  have heq : {p : (Fin n → Angle × Angle) × ℂ |
      ((1 - s) • pt (p.1 i).1 + s • pt (p.1 i).2) ∈ polyClosed p.1 p.2} =
      ⋂ k : Fin n, ({p | pt (p.1 k).1 ≠ pt (p.1 k).2}ᶜ ∪
        {p | 0 ≤ chordDet p.1 k p.2 *
          chordDet p.1 k ((1 - s) • pt (p.1 i).1 + s • pt (p.1 i).2)}) := by
    ext p; simp [polyClosed, imp_iff_not_or]
  rw [heq]
  refine MeasurableSet.iInter fun k => (measurableSet_pt_ne k).compl.union ?_
  have hp1 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ => pt (p.1 i).1) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_fst.comp ((continuous_apply i).comp continuous_fst)))
  have hp2 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ => pt (p.1 i).2) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
  have hw_cont : Continuous (fun p : (Fin n → Angle × Angle) × ℂ =>
      chordDet p.1 k ((1 - s) • pt (p.1 i).1 + s • pt (p.1 i).2)) :=
    (chordDet_joint_continuous k).comp (continuous_fst.prodMk
      ((Continuous.smul (continuous_const (y := (1 - s : ℝ))) hp1).add
        (Continuous.smul (continuous_const (y := (s : ℝ))) hp2)))
  exact (isClosed_le continuous_const ((chordDet_joint_continuous k).mul hw_cont)).measurableSet

private lemma measurableSet_exists_inner (n : ℕ) :
    MeasurableSet {p : (Fin n → Angle × Angle) × ℂ |
      ∃ F : Face p.1, p.2 ∈ F.val ∧ IsInner F} := by
  let A : Set ((Fin n → Angle × Angle) × ℂ) :=
    {p | p.2 ∈ Metric.ball (0 : ℂ) 1} ∩
    (⋂ i : Fin n, ({p | pt (p.1 i).1 ≠ pt (p.1 i).2}ᶜ ∪ {p | chordDet p.1 i p.2 ≠ 0}))
  let B : Set ((Fin n → Angle × Angle) × ℂ) :=
    ⋃ m : ℕ, ⋂ q : ℚ × ℚ, ({p | (⟨q.1, q.2⟩ : ℂ) ∈ polyOpen p.1 p.2}ᶜ ∪
      {p | ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ 1 - 1 / ((m : ℝ) + 1)})
  have hA : MeasurableSet A := by
    refine (Metric.isOpen_ball.preimage continuous_snd).measurableSet.inter
      (MeasurableSet.iInter fun i => (measurableSet_pt_ne i).compl.union ?_)
    exact (isClosed_eq (chordDet_joint_continuous i) continuous_const).measurableSet.compl
  have hB : MeasurableSet B := by
    refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
      (measurableSet_mem_polyOpen_const ⟨q.1, q.2⟩).compl.union ?_
    by_cases h : ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ 1 - 1 / ((m : ℝ) + 1) <;> simp [h]
  have heq : {p : (Fin n → Angle × Angle) × ℂ |
      ∃ F : Face p.1, p.2 ∈ F.val ∧ IsInner F} = A ∩ B := by
    ext p
    rw [mem_setOf_eq, exists_inner_face_iff]
    constructor
    · rintro ⟨hball, hdet, hpoly⟩
      have hself : p.2 ∈ polyOpen p.1 p.2 := (mem_polyOpen_self_iff p.1 p.2).mpr hdet
      refine ⟨⟨hball, mem_iInter.mpr fun i => ?_⟩, ?_⟩
      · simp only [mem_union, mem_compl_iff, mem_setOf_eq]
        exact (imp_iff_not_or.mp (hdet i))
      · obtain ⟨m, hm⟩ := (polyClosed_subset_ball_iff_rat hself).mp hpoly
        exact mem_iUnion.mpr ⟨m, mem_iInter.mpr fun q => by
          simp only [mem_union, mem_compl_iff, mem_setOf_eq]
          exact imp_iff_not_or.mp (hm q)⟩
    · rintro ⟨⟨hball, hdet_mem⟩, hB_mem⟩
      have hdet : ∀ i : Fin n, pt (p.1 i).1 ≠ pt (p.1 i).2 → chordDet p.1 i p.2 ≠ 0 := by
        intro i hne
        have := mem_iInter.mp hdet_mem i
        simp only [mem_union, mem_compl_iff, mem_setOf_eq] at this
        exact this.resolve_left (not_not.mpr hne)
      have hself : p.2 ∈ polyOpen p.1 p.2 := (mem_polyOpen_self_iff p.1 p.2).mpr hdet
      refine ⟨hball, hdet, (polyClosed_subset_ball_iff_rat hself).mpr ?_⟩
      obtain ⟨m, hm⟩ := mem_iUnion.mp hB_mem
      refine ⟨m, fun q hq => ?_⟩
      have := mem_iInter.mp hm q
      simp only [mem_union, mem_compl_iff, mem_setOf_eq] at this
      exact this.resolve_left (not_not.mpr hq)
  rw [heq]
  exact hA.inter hB

theorem thm_meas (n j : ℕ) :
    MeasurableSet {p : (Fin n → Angle × Angle) × ℂ |
      ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F} := by
  let E_inner : Set ((Fin n → Angle × Angle) × ℂ) :=
    {p | ∃ F : Face p.1, p.2 ∈ F.val ∧ IsInner F}
  let E_edge (i : Fin n) : Set ((Fin n → Angle × Angle) × ℂ) :=
    {p | pt (p.1 i).1 ≠ pt (p.1 i).2} ∩
    ⋃ s1 : ℚ, ⋃ s2 : ℚ,
      if s1 < s2 then
        {p | ((1 - (s1 : ℝ)) • pt (p.1 i).1 + (s1 : ℝ) • pt (p.1 i).2) ∈ polyClosed p.1 p.2} ∩
        {p | ((1 - (s2 : ℝ)) • pt (p.1 i).1 + (s2 : ℝ) • pt (p.1 i).2) ∈ polyClosed p.1 p.2}
      else ∅
  have hE_edge : ∀ i : Fin n, MeasurableSet (E_edge i) := fun i =>
    (measurableSet_pt_ne i).inter (MeasurableSet.iUnion fun s1 => MeasurableSet.iUnion fun s2 => by
      split_ifs
      · exact (measurableSet_mem_polyClosed_param i s1).inter
          (measurableSet_mem_polyClosed_param i s2)
      · exact MeasurableSet.empty)
  have heq : {p : (Fin n → Angle × Angle) × ℂ |
      ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F} =
      E_inner ∩ ⋃ S ∈ (Finset.univ.powersetCard j : Finset (Finset (Fin n))),
        (⋂ i ∈ S, E_edge i) ∩ (⋂ i ∈ Sᶜ, (E_edge i)ᶜ) := by
    ext p
    simp only [mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_compl_iff, E_inner]
    constructor
    · rintro ⟨F, hzF, hInner, hcard⟩
      refine ⟨⟨F, hzF, hInner⟩, ?_⟩
      let S : Finset (Fin n) := Finset.univ.filter (fun i => supportsEdge p.1 i F.val)
      have hS_card : S.card = j := by
        have h1 : Nat.card {i : Fin n // supportsEdge p.1 i F.val} = S.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        unfold sideCount at hcard
        linarith [hcard]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_, ?_⟩
      · intro i hi
        have hsup : supportsEdge p.1 i F.val := (Finset.mem_filter.mp hi).2
        obtain ⟨hne, s1, s2, hs12, h1, h2⟩ := (supportsEdge_iff_rat hzF hInner i).mp hsup
        refine ⟨hne, mem_iUnion.mpr ⟨s1, mem_iUnion.mpr ⟨s2, ?_⟩⟩⟩
        rw [if_pos hs12]
        exact ⟨h1, h2⟩
      · intro i hi hmem
        have hnsup : ¬ supportsEdge p.1 i F.val := by
          intro hsup
          exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsup⟩)
        rcases hmem with ⟨hne, hm⟩
        obtain ⟨s1, hm1⟩ := mem_iUnion.mp hm
        obtain ⟨s2, hm2⟩ := mem_iUnion.mp hm1
        split_ifs at hm2 with hs12
        · exact hnsup ((supportsEdge_iff_rat hzF hInner i).mpr ⟨hne, s1, s2, hs12, hm2.1, hm2.2⟩)
        · exact hm2
    · rintro ⟨⟨F, hzF, hInner⟩, S, hS_mem, hIn, hOut⟩
      refine ⟨F, hzF, hInner, ?_⟩
      have hS_card : S.card = j := (Finset.mem_powersetCard.mp hS_mem).2
      have hfilt : Finset.univ.filter (fun i => supportsEdge p.1 i F.val) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hsup
          by_contra hnot
          have hi : i ∈ Sᶜ := Finset.mem_compl.mpr hnot
          obtain ⟨hne, s1, s2, hs12, h1, h2⟩ := (supportsEdge_iff_rat hzF hInner i).mp hsup
          exact hOut i hi ⟨hne, mem_iUnion.mpr ⟨s1, mem_iUnion.mpr ⟨s2, by rw [if_pos hs12]; exact ⟨h1, h2⟩⟩⟩⟩
        · intro hi
          rcases hIn i hi with ⟨hne, hm⟩
          obtain ⟨s1, hm1⟩ := mem_iUnion.mp hm
          obtain ⟨s2, hm2⟩ := mem_iUnion.mp hm1
          split_ifs at hm2 with hs12
          · exact (supportsEdge_iff_rat hzF hInner i).mpr ⟨hne, s1, s2, hs12, hm2.1, hm2.2⟩
          · exact hm2.elim
      rw [sideCount, Nat.card_eq_fintype_card, Fintype.card_subtype, hfilt, hS_card]
  rw [heq]
  refine (measurableSet_exists_inner n).inter ?_
  refine Finset.measurableSet_biUnion _ fun S _ => ?_
  exact (Finset.measurableSet_biInter _ fun i _ => hE_edge i).inter
    (Finset.measurableSet_biInter _ fun i _ => (hE_edge i).compl)

-- ============================================================
-- Part 2: Single-chord (p, θ) pushforward and geometric bounds
-- ============================================================

end OMA.P_mo_481060_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_481060_R2_H1_R1_H1_R1.H1 :=
  OMA.P_mo_481060_R2_H1_R1_H1_R1_H1.thm_meas
