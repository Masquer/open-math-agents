import OMAStatements.S_mo_279281
import Mathlib

/-!
MathOverflow 279281. The three-way classification fails as stated. Take a = 1/2 and s = -1. The function
Phi is positive and monotone, so g x = Phi (-x - 1) / 2 - Phi (-x) ≤ Phi (-x) / 2 - Phi (-x) < 0 for
every x. In particular g is negative at the critical point, and the third part would give two zeros of a
function that has none.
-/

namespace OMA.MO279281

open OMA.S_mo_279281 MeasureTheory

lemma gauss_integrable : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by
  have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  show Real.exp (-(1 / 2) * u ^ 2) = Real.exp (-(u ^ 2) / 2)
  congr 1
  ring

lemma Phi_pos (z : ℝ) : 0 < Phi z := by
  unfold Phi
  refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le) gauss_integrable.integrableOn]
  have hs : Function.support (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) = Set.univ := by
    ext u
    simp [Real.exp_ne_zero]
  rw [hs, Set.univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

lemma Phi_mono {y z : ℝ} (h : y ≤ z) : Phi y ≤ Phi z := by
  unfold Phi
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  exact setIntegral_mono_set gauss_integrable.integrableOn
    (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
    (Set.Iic_subset_Iic.2 h).eventuallyLE

lemma g_neg (x : ℝ) : g (1 / 2) (-1) x < 0 := by
  unfold g
  have h1 : Phi (-x + -1) ≤ Phi (-x) := Phi_mono (by linarith)
  have h2 := Phi_pos (-x)
  linarith

end OMA.MO279281

open OMA.S_mo_279281 OMA.MO279281 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279281.main) := by
  intro h
  obtain ⟨-, -, h3⟩ := h (1 / 2) (-1) (by norm_num) (by norm_num)
  obtain ⟨x, -, -, hx, -⟩ := h3 (g_neg _)
  exact (g_neg x).ne hx
