import OMAStatements.S_mo_115003
import Mathlib

namespace OMA.MO115003

open OMA.S_mo_115003

open OMA.S_mo_115003

theorem main' : 
    ∀ (a : ℕ → ℝ) (r : ℝ), 0 ≤ r → r < 1 → (∀ n, |a (n + 1)| ≤ r * |a n|) →
    (∀ n, |a n| ≤ r ^ n * |a 0|) ∧
      Filter.Tendsto a Filter.atTop (nhds 0)
    := by
  intro a r hr0 hr1 h
  have hb : ∀ n, |a n| ≤ r ^ n * |a 0| := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      calc |a (k + 1)| ≤ r * |a k| := h k
        _ ≤ r * (r ^ k * |a 0|) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (k + 1) * |a 0| := by ring
  refine ⟨hb, ?_⟩
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |a 0|
  rw [zero_mul] at h0
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n) h0

end OMA.MO115003

theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  exact OMA.MO115003.main'
