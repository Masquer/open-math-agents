import OMAStatements.S_mo_252483
import Mathlib

open OMA.S_mo_252483 in
theorem OMA.solution : type_of% @OMA.S_mo_252483.main := by
  intro t ht v
  have hc : 0 < 1 / Real.sqrt (4 * Real.pi * t) := by positivity
  have h4 : 0 < 1 / (4 * t) := by positivity
  have hnat : Summable (fun n : ℕ => Real.exp (-((n : ℝ) ^ 2) / (4 * t))) := by
    have hgeo : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-(1 / (4 * t))))) :=
      Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos h4)
    refine hgeo.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        nlinarith
    have e1 : -((n : ℝ) ^ 2) / (4 * t) = -((n : ℝ) ^ 2 * (1 / (4 * t))) := by ring
    have e2 : (n : ℝ) * (-(1 / (4 * t))) = -((n : ℝ) * (1 / (4 * t))) := by ring
    rw [e1, e2]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hn h4.le)
  have hsum : Summable (fun k : ℤ => Real.exp (-((k : ℝ) ^ 2) / (4 * t))) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine hnat.congr (fun n => ?_)
      simp
    · refine hnat.congr (fun n => ?_)
      simp
  unfold circleDiagonal
  refine mul_lt_mul_of_pos_left ?_ hc
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, (v s) ^ 2 :=
    intervalIntegral.integral_nonneg ht.le (fun s _ => sq_nonneg (v s))
  have h1 : Real.exp (-(∫ s in (0 : ℝ)..t, (v s) ^ 2) / 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have h2 := hsum.sum_le_tsum {0, 1} (fun k _ => (Real.exp_pos _).le)
  rw [Finset.sum_pair (by norm_num)] at h2
  have hf0 : Real.exp (-(((0 : ℤ) : ℝ) ^ 2) / (4 * t)) = 1 := by simp
  have hf1 : 0 < Real.exp (-(((1 : ℤ) : ℝ) ^ 2) / (4 * t)) := Real.exp_pos _
  rw [hf0] at h2
  linarith
