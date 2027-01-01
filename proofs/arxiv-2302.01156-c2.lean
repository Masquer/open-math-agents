import OMAStatements.S_arxiv_2302_01156_c2
import Mathlib

namespace BandCov
open OMA.S_arxiv_2302_01156_c2 Filter

noncomputable def z (θ φ : ℝ) : ℂ := (Real.cos θ : ℂ) + Complex.I * (Real.sin θ * Real.cos φ : ℝ)

lemma z_re (θ φ : ℝ) : (z θ φ).re = Real.cos θ := by simp [z, -Complex.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin]
lemma z_im (θ φ : ℝ) : (z θ φ).im = Real.sin θ * Real.cos φ := by
  simp [z, -Complex.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma im_sq (θ φ : ℝ) : (Real.sin θ * Real.cos φ) ^ 2 ≤ Real.sin θ ^ 2 := by
  rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one φ)

lemma z_norm (θ φ : ℝ) : ‖z θ φ‖ ≤ 1 := by
  rw [← abs_of_nonneg (norm_nonneg (z θ φ)), ← sq_le_one_iff_abs_le_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, z_re, z_im]
  nlinarith [im_sq θ φ, Real.sin_sq_add_cos_sq θ]

lemma z_sub (θ φ : ℝ) : ‖z θ φ - 1‖ ≤ |θ| := by
  rw [← abs_of_nonneg (norm_nonneg (z θ φ - 1)), ← sq_le_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, z_re, z_im, Complex.one_re, Complex.one_im]
  nlinarith [im_sq θ φ, Real.sin_sq_add_cos_sq θ, Real.one_sub_sq_div_two_le_cos (x := θ)]

lemma pow_diff (w : ℂ) (h : ‖w‖ ≤ 1) (l m : ℕ) : ‖w ^ l - w ^ (l + m)‖ ≤ m * ‖w - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : w ^ l - w ^ (l + (m + 1)) = (w ^ l - w ^ (l + m)) - w ^ (l + m) * (w - 1) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    have : ‖w‖ ^ (l + m) ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (w - 1))
    push_cast; linarith

lemma cont (l : ℕ) (θ : ℝ) : Continuous fun φ => ((z θ φ) ^ l).re := by
  unfold z; fun_prop

lemma leg_diff (θ : ℝ) {l n : ℕ} (h : l ≤ n) :
    |legendreCos l θ - legendreCos n θ| ≤ ((n : ℝ) - l) * |θ| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  change |(1 / Real.pi) * (∫ φ in (0 : ℝ)..Real.pi, ((z θ φ) ^ l).re) -
    (1 / Real.pi) * (∫ φ in (0 : ℝ)..Real.pi, ((z θ φ) ^ (l + m)).re)| ≤ _
  rw [← mul_sub, ← intervalIntegral.integral_sub ((cont l θ).intervalIntegrable _ _)
    ((cont (l + m) θ).intervalIntegrable _ _), abs_mul, abs_of_pos (by positivity)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
    (f := fun φ => ((z θ φ) ^ l).re - ((z θ φ) ^ (l + m)).re) (C := m * |θ|) (fun φ _ => by
      rw [← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans ((pow_diff _ (z_norm θ φ) l m).trans ?_)
      exact mul_le_mul_of_nonneg_left (z_sub θ φ) (Nat.cast_nonneg _))
  rw [sub_zero, abs_of_pos Real.pi_pos, Real.norm_eq_abs] at this
  calc _ ≤ 1 / Real.pi * (m * |θ| * Real.pi) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by field_simp; push_cast; ring

lemma wpos {a n : ℕ} (h : a ≤ n) : 0 < ∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1) :=
  Finset.sum_pos (fun _ _ => by positivity) ⟨a, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩

theorem one (a n : ℕ) (θ : ℝ) (h : a ≤ n) :
    |bandCov a n θ - legendreCos n θ| ≤ ((n : ℝ) - a) * |θ| := by
  have hw := wpos h
  have e : bandCov a n θ - legendreCos n θ =
      (∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1) * (legendreCos l θ - legendreCos n θ)) /
        ∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold bandCov; field_simp
  rw [e, abs_div, abs_of_pos hw, div_le_iff₀ hw, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [Finset.mem_Icc] at hl
  rw [abs_mul, abs_of_pos (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ((leg_diff θ hl.2).trans ?_) (by positivity)
  have : (a : ℝ) ≤ l := by exact_mod_cast hl.1
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem two (a n : ℕ → ℕ) (h : ∀ k, a k ≤ n k) (hn : Tendsto n atTop atTop)
    (hc : Tendsto (fun k => (a k : ℝ) / n k) atTop (nhds 1)) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ ψ : ℝ, |ψ| ≤ C →
        |bandCov (a k) (n k) (ψ / n k) - legendreCos (n k) (ψ / n k)| ≤ ε := by
  have t : Tendsto (fun k => (1 - (a k : ℝ) / n k) * C) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hc).mul_const C
  filter_upwards [t.eventually (gt_mem_nhds hε), hn.eventually (eventually_gt_atTop 0)] with k h1 h2 ψ hψ
  refine (one _ _ _ (h k)).trans (le_trans ?_ h1.le)
  have hp : (0 : ℝ) < n k := by exact_mod_cast h2
  have ha : (a k : ℝ) ≤ n k := by exact_mod_cast h k
  rw [abs_div, abs_of_pos hp]
  calc ((n k : ℝ) - a k) * (|ψ| / n k) = (1 - (a k : ℝ) / n k) * |ψ| := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hψ (by rw [sub_nonneg, div_le_one hp]; exact ha)

theorem three (a n : ℕ) (h : a ≤ n) :
    meanEigenvalue a n = (((n : ℝ) + 1) ^ 2 + (a : ℝ) ^ 2 - 1) / 2 := by
  have hw := wpos h
  have e : ∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 - a ^ 2 ∧
      ∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1) * (l * (l + 1)) =
        (((n : ℝ) + 1) ^ 2 - a ^ 2) * ((((n : ℝ) + 1) ^ 2 + (a : ℝ) ^ 2 - 1) / 2) := by
    clear hw
    induction n, h using Nat.le_induction with
    | base => simp only [Finset.Icc_self, Finset.sum_singleton]; constructor <;> ring
    | succ n h ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih.1, ih.2]
      push_cast; constructor <;> ring
  unfold meanEigenvalue
  rw [div_eq_iff hw.ne', e.2, e.1]; ring

theorem four (a n : ℕ → ℕ) (c : ℝ) (h : ∀ k, a k ≤ n k) (hn : Tendsto n atTop atTop)
    (hc : Tendsto (fun k => (a k : ℝ) / n k) atTop (nhds c)) :
    Tendsto (fun k => meanEigenvalue (a k) (n k) / ((n k : ℝ) * (n k + 1))) atTop (nhds ((1 + c ^ 2) / 2)) ∧
        ((1 + c ^ 2) / 2 = 1 ↔ c = 1) := by
  constructor
  · have u : Tendsto (fun k => ((n k : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    have t : Tendsto (fun k => (1 + 2 * ((n k : ℝ))⁻¹ + ((a k : ℝ) / n k) ^ 2) / (2 * (1 + ((n k : ℝ))⁻¹)))
        atTop (nhds ((1 + 2 * 0 + c ^ 2) / (2 * (1 + 0)))) :=
      ((tendsto_const_nhds.add (u.const_mul 2)).add (hc.pow 2)).div
        ((tendsto_const_nhds.add u).const_mul 2) (by norm_num)
    have e : (1 + 2 * 0 + c ^ 2) / (2 * (1 + 0)) = (1 + c ^ 2) / 2 := by ring
    rw [e] at t
    refine t.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k h2
    have hp : (0 : ℝ) < n k := by exact_mod_cast h2
    rw [three _ _ (h k)]
    field_simp
    ring
  · have c0 : 0 ≤ c := ge_of_tendsto' hc fun k => by positivity
    constructor
    · intro h; nlinarith
    · rintro rfl; norm_num

end BandCov

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156_c2.main :=
  ⟨BandCov.one, fun a n h hn hc C ε hε => BandCov.two a n h hn hc C ε hε, BandCov.three, BandCov.four⟩
