import OMAStatements.S_mo_253356
import Mathlib

namespace OMA.MO253356

theorem hAA : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
    !![Complex.I, 0; 0, -Complex.I] = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem hBB : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem hAB : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] +
    !![0, 1; -1, 0] * !![Complex.I, 0; 0, -Complex.I] = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem no_real_conj (P Q A B : Matrix (Fin 2) (Fin 2) ℂ) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hA : A * A = -1) (hB : B * B = -1) (hC : A * B + B * A = 0)
    (a b c e f g : ℝ)
    (ha : (P * A * Q) 0 0 = (a : ℂ)) (hb : (P * A * Q) 0 1 = (b : ℂ))
    (hc : (P * A * Q) 1 0 = (c : ℂ)) (he : (P * B * Q) 0 0 = (e : ℂ))
    (hf : (P * B * Q) 0 1 = (f : ℂ)) (hg : (P * B * Q) 1 0 = (g : ℂ)) : False := by
  have h1 : (P * A * Q) * (P * A * Q) = -1 := by
    calc (P * A * Q) * (P * A * Q) = P * A * (Q * P) * A * Q := by simp only [Matrix.mul_assoc]
      _ = P * (A * A) * Q := by rw [hQP]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = -1 := by rw [hA]; simp [hPQ]
  have h2 : (P * B * Q) * (P * B * Q) = -1 := by
    calc (P * B * Q) * (P * B * Q) = P * B * (Q * P) * B * Q := by simp only [Matrix.mul_assoc]
      _ = P * (B * B) * Q := by rw [hQP]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = -1 := by rw [hB]; simp [hPQ]
  have h3 : (P * A * Q) * (P * B * Q) + (P * B * Q) * (P * A * Q) = 0 := by
    calc (P * A * Q) * (P * B * Q) + (P * B * Q) * (P * A * Q)
        = P * A * (Q * P) * B * Q + P * B * (Q * P) * A * Q := by simp only [Matrix.mul_assoc]
      _ = P * (A * B + B * A) * Q := by
          rw [hQP]
          simp only [Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      _ = 0 := by rw [hC]; simp
  have e1 : (P * A * Q) 0 0 * (P * A * Q) 0 0 + (P * A * Q) 0 1 * (P * A * Q) 1 0 = -1 := by
    have h := congrFun (congrFun h1 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [h]
    simp
  have e2 : (P * B * Q) 0 0 * (P * B * Q) 0 0 + (P * B * Q) 0 1 * (P * B * Q) 1 0 = -1 := by
    have h := congrFun (congrFun h2 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [h]
    simp
  have e3 : (P * A * Q) 0 0 * (P * B * Q) 0 0 + (P * A * Q) 0 1 * (P * B * Q) 1 0 +
      ((P * B * Q) 0 0 * (P * A * Q) 0 0 + (P * B * Q) 0 1 * (P * A * Q) 1 0) = 0 := by
    have h := congrFun (congrFun h3 0) 0
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    rw [h]
    simp
  rw [ha, hb, hc] at e1
  rw [he, hf, hg] at e2
  rw [ha, hb, hc, he, hf, hg] at e3
  have r1 : a * a + b * c = -1 := by exact_mod_cast e1
  have r2 : e * e + f * g = -1 := by exact_mod_cast e2
  have r3 : a * e + b * g + (e * a + f * c) = 0 := by exact_mod_cast e3
  have key : (a * f - b * e) ^ 2 + f ^ 2 + b ^ 2 = 0 := by
    linear_combination f ^ 2 * r1 + b ^ 2 * r2 - b * f * r3
  have hb2 : b ^ 2 ≤ 0 := by linarith [sq_nonneg (a * f - b * e), sq_nonneg f]
  have hb0 : b = 0 := by
    have h : b ^ 2 = 0 := le_antisymm hb2 (sq_nonneg b)
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h
  rw [hb0] at r1
  nlinarith [mul_self_nonneg a]

end OMA.MO253356

open OMA.S_mo_253356 OMA.MO253356 in
theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  refine ⟨!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0], ?_, ?_, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · simp [Matrix.det_fin_two_of]
  · simp [Matrix.det_fin_two_of]
  · simp [Matrix.trace_fin_two_of]
  · simp [Matrix.trace_fin_two_of]
  · simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro R hR ⟨g, hA, hB⟩
    have hreal : ∀ z ∈ R, ∃ r : ℝ, z = (r : ℂ) := fun z hz =>
      ⟨z.re, Complex.ext (by simp) (by simp [hR z hz])⟩
    obtain ⟨a, ha⟩ := hreal _ (hA 0 0)
    obtain ⟨b, hb⟩ := hreal _ (hA 0 1)
    obtain ⟨c, hc⟩ := hreal _ (hA 1 0)
    obtain ⟨e, he⟩ := hreal _ (hB 0 0)
    obtain ⟨f, hf⟩ := hreal _ (hB 0 1)
    obtain ⟨g', hg⟩ := hreal _ (hB 1 0)
    exact no_real_conj _ _ _ _ g.inv_mul g.mul_inv hAA hBB hAB a b c e f g' ha hb hc he hf hg
