import OMAStatements.S_mo_345963
import Mathlib

namespace OMA.MO345963

open OMA.S_mo_345963
open Filter
open scoped Topology

theorem e00 (m : ℕ) : coprimeMatrix 2 m (-2) 0 0 = (Real.exp^[m]) 1 := by
  simp [coprimeMatrix]

theorem e01 (m : ℕ) : coprimeMatrix 2 m (-2) 0 1 = (Real.exp^[m]) 1 := by
  simp [coprimeMatrix]

theorem four : (1 / ((2 : ℕ) : ℂ) ^ (-2 : ℂ)).re = 4 := by
  rw [Complex.cpow_neg]
  have h : ((2 : ℕ) : ℂ) ^ (2 : ℂ) = 4 := by
    have h2 : ((2 : ℕ) : ℂ) ^ (2 : ℂ) = ((2 : ℕ) : ℂ) ^ ((2 : ℕ) : ℂ) := by norm_num
    rw [h2, Complex.cpow_natCast]
    norm_num
  rw [h]
  norm_num

theorem e10 (m : ℕ) : coprimeMatrix 2 m (-2) 1 0 = (Real.exp^[m]) 4 := by
  have h := four
  simp [coprimeMatrix] at h ⊢
  rw [← h]

theorem e11 (m : ℕ) : coprimeMatrix 2 m (-2) 1 1 = 0 := by
  simp [coprimeMatrix]

theorem iter_pos (c : ℝ) (hc : 0 < c) : ∀ k : ℕ, 0 < (Real.exp^[k]) c := by
  intro k
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Real.exp_pos _

theorem one_le_iter : ∀ m : ℕ, 1 ≤ (Real.exp^[m]) 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h := Real.add_one_le_exp ((Real.exp^[m]) 1)
    linarith

theorem four_le_iter : ∀ m : ℕ, 4 ≤ (Real.exp^[m]) 4 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h := Real.add_one_le_exp ((Real.exp^[m]) 4)
    linarith

theorem L : ∀ k : ℕ, (Real.exp^[k]) 2 + 2 ≤ (Real.exp^[k]) 4 := by
  intro k
  induction k with
  | zero => norm_num [Function.iterate_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : Real.exp ((Real.exp^[k]) 2 + 2) ≤ Real.exp ((Real.exp^[k]) 4) :=
      Real.exp_le_exp.mpr ih
    rw [Real.exp_add] at h1
    have h2 : 3 ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp ((Real.exp^[k]) 2) := by
      have h := Real.add_one_le_exp ((Real.exp^[k]) 2)
      have hpos := iter_pos 2 (by norm_num) k
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]

theorem M (c : ℝ) : ∀ (k : ℕ) (y : ℝ), (Real.exp^[k]) c ≤ y → c ≤ (Real.log^[k]) y := by
  intro k
  induction k with
  | zero =>
    intro y hy
    simpa using hy
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply'] at hy
    rw [Function.iterate_succ_apply]
    have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
    exact ih (Real.log y) ((Real.le_log_iff_exp_le hypos).mpr hy)

theorem quad (a b μ : ℝ) (ha : 1 ≤ a) (hb : 4 ≤ b) (h : μ ^ 2 = a * μ + a * b) :
    b / 2 ≤ μ ^ 2 := by
  rcases le_or_gt 0 μ with hμ | hμ
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (add_nonneg hμ (by linarith : (0 : ℝ) ≤ b))]
  · rcases le_or_gt (-μ) (b / 2) with h2 | h2
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : (0 : ℝ) ≤ b + μ)]
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < -μ - b / 2) (by linarith : (0 : ℝ) < -μ + b / 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ b) (sub_nonneg.mpr hb)]

theorem chain (k : ℕ) (x : ℝ) (hx : 0 < x) (h : (Real.exp^[k + 2]) 4 / 2 ≤ x ^ 2) :
    2 ≤ (Real.log^[k + 2]) x := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  have hE0 := four_le_iter k
  have hL := L k
  obtain ⟨E0, hE0def⟩ : ∃ E0 : ℝ, E0 = (Real.exp^[k]) 4 := ⟨_, rfl⟩
  rw [← hE0def] at h hE0 hL
  have hl2 : Real.log 2 ≤ 1 := by
    have h9 := Real.log_two_lt_d9
    norm_num at h9
    linarith
  have hpos1 : 0 < Real.exp (Real.exp E0) / 2 := by positivity
  have s1 := Real.log_le_log hpos1 h
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, Real.log_pow] at s1
  push_cast at s1
  have hexp : E0 + 1 ≤ Real.exp E0 := Real.add_one_le_exp E0
  have s1' : Real.exp E0 / 4 ≤ Real.log x := by linarith
  have hpos2 : 0 < Real.exp E0 / 4 := by positivity
  have s2 := Real.log_le_log hpos2 s1'
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at s2
  have hl4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  exact M 2 k (Real.log (Real.log x)) (by linarith)

theorem eig (m : ℕ) (μ : ℝ)
    (h : Module.End.HasEigenvalue ((coprimeMatrix 2 m (-2)).toLin') μ) :
    μ ^ 2 = (Real.exp^[m]) 1 * μ + (Real.exp^[m]) 1 * (Real.exp^[m]) 4 := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv1 := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  rw [Matrix.toLin'_apply] at hv1
  have h0 := congrFun hv1 0
  have h1 := congrFun hv1 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [e00, e01] at h0
  rw [e10, e11] at h1
  have ha := one_le_iter m
  have hv00 : v 0 ≠ 0 := by
    intro hz
    apply hv0
    rw [hz] at h0 h1
    have hz1 : v 1 = 0 := by
      have h5 : (Real.exp^[m]) 1 * v 1 = 0 := by linarith
      rcases mul_eq_zero.mp h5 with h6 | h6
      · linarith
      · exact h6
    ext i
    fin_cases i <;> simp [hz, hz1]
  apply mul_right_cancel₀ hv00
  linear_combination (-μ) * h0 - (Real.exp^[m]) 1 * h1

theorem main' : ¬ ∃ eigenvalue : ℕ → ℝ,
      (∀ m, Module.End.HasEigenvalue ((coprimeMatrix 2 m (-2)).toLin') (eigenvalue m)) ∧
      Tendsto (fun m => Real.sign (eigenvalue m) *
        (Real.log^[m]) |eigenvalue m|) atTop (𝓝 1) := by
  rintro ⟨ev, hev, ht⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
  have hd := hN (N + 2) (by omega)
  rw [Real.dist_eq] at hd
  have hq := eig (N + 2) (ev (N + 2)) (hev (N + 2))
  have hb4 := four_le_iter (N + 2)
  have hb := quad _ _ _ (one_le_iter (N + 2)) hb4 hq
  have hne : ev (N + 2) ≠ 0 := by
    intro h0
    have h00 : (ev (N + 2)) ^ 2 = 0 := by
      rw [h0]
      ring
    rw [h00] at hb
    linarith
  have habs : 0 < |ev (N + 2)| := abs_pos.mpr hne
  have hc := chain N |ev (N + 2)| habs (by rw [sq_abs]; exact hb)
  have hlt := abs_lt.mp hd
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [Real.sign_of_neg hneg] at hlt
    linarith [hlt.1]
  · rw [Real.sign_of_pos hpos] at hlt
    linarith [hlt.2]

end OMA.MO345963

theorem OMA.solution : type_of% @OMA.S_mo_345963.main := by
  exact OMA.MO345963.main'
