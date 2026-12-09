import OMAStatements.S_mo_308001
import Mathlib

open OMA.S_mo_308001 in
theorem OMA.solution : type_of% @OMA.S_mo_308001.main := by
  intro N hN2 T d f hH htr0 htr hanti hcomm
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have key : ∀ (v : Fin (N ^ 2 - 1) → ℂ) (e : Fin (N ^ 2 - 1)),
      Matrix.trace ((∑ c, v c • T c) * T e) = v e / 2 := by
    intro v e
    rw [Finset.sum_mul, Matrix.trace_sum]
    have h1 : ∀ c ∈ Finset.univ, Matrix.trace (v c • T c * T e) = if c = e then v c / 2 else 0 := by
      intro c _
      rw [Matrix.smul_mul, Matrix.trace_smul, htr, smul_eq_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' Finset.univ e (fun c => v c / 2)]
    simp
  have key0 : ∀ (v : Fin (N ^ 2 - 1) → ℂ), Matrix.trace (∑ x, v x • T x) = 0 := by
    intro v
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.trace_smul, htr0, smul_zero]
  have key2 : ∀ (v w : Fin (N ^ 2 - 1) → ℂ),
      Matrix.trace ((∑ x, v x • T x) * (∑ y, w y • T y)) = (∑ y, v y * w y) / 2 := by
    intro v w
    rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, key, smul_eq_mul]
    ring
  have key3 : ∀ (α β : ℂ) (v w : Fin (N ^ 2 - 1) → ℂ),
      Matrix.trace ((α • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ x, v x • T x) *
        (β • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ y, w y • T y)) =
      α * β * N + (∑ y, v y * w y) / 2 := by
    intro α β v w
    rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, key2,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, one_mul, one_mul, mul_one,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, key0, key0,
      Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    ring
  have hδ : ∀ a b : Fin (N ^ 2 - 1),
      (if a = b then (1 / (N : ℂ)) else 0) = (if a = b then (1 : ℂ) else 0) / N := by
    intro a b
    split_ifs <;> simp
  have h1 : ∀ a b c, d a b c = 2 * Matrix.trace ((T a * T b + T b * T a) * T c) := by
    intro a b c
    rw [hanti, add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, one_mul, htr0, smul_zero,
      zero_add, key]
    ring
  have hcyc : ∀ a b c, d a b c = d c a b := by
    intro a b c
    rw [h1 a b c, h1 c a b, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_mul_cycle (T a) (T b) (T c), Matrix.trace_mul_cycle (T a) (T c) (T b)]
  have hpair : ∀ a c b e, Matrix.trace ((T a * T c + T c * T a) * (T b * T e + T e * T b)) =
      (if a = c then (1 : ℂ) else 0) * (if b = e then (1 : ℂ) else 0) / N +
        (∑ g, d a c g * d b e g) / 2 := by
    intro a c b e
    rw [hanti a c, hanti b e, key3, hδ, hδ]
    field_simp
  have cyc : ∀ X Y Z W : Matrix (Fin N) (Fin N) ℂ,
      Matrix.trace (X * Y * Z * W) = Matrix.trace (W * X * Y * Z) := by
    intro X Y Z W
    rw [Matrix.trace_mul_comm]
    simp only [mul_assoc]
  refine ⟨h1, fun a b c => ⟨hcyc a b c, ?_⟩, ?_, ?_⟩
  · rw [h1 a b c, h1 b a c, add_comm (T a * T b)]
  · intro b c g h
    rw [hpair b c g h]
    have hs : ∑ a, d a b c * d a g h = ∑ y, d b c y * d g h y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hcyc y b c, hcyc c y b, hcyc y g h, hcyc h y g]
    rw [hs]
    field_simp
    ring
  · intro a b c e
    have hF : Matrix.trace ((T a * T b - T b * T a) * (T c * T e - T e * T c)) =
        -((∑ g, f a b g * f c e g) / 2) := by
      rw [hcomm a b, hcomm c e, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        key2, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
      ring
    have hD1 := hpair a c b e
    have hD2 := hpair b c a e
    have tid : -Matrix.trace ((T a * T b - T b * T a) * (T c * T e - T e * T c)) =
        Matrix.trace ((T a * T c + T c * T a) * (T b * T e + T e * T b)) -
          Matrix.trace ((T b * T c + T c * T b) * (T a * T e + T e * T a)) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub, ← mul_assoc]
      have q1 := cyc (T a) (T c) (T e) (T b)
      have q2 := cyc (T c) (T a) (T e) (T b)
      have q3 := cyc (T c) (T b) (T e) (T a)
      have q4 := cyc (T a) (T b) (T e) (T c)
      have q5 := cyc (T b) (T c) (T e) (T a)
      have q6 := cyc (T b) (T a) (T e) (T c)
      linear_combination q4 - q1 - q6 + q3 - q2 + q5
    rw [hF, hD1, hD2] at tid
    rw [Finset.sum_sub_distrib]
    have e1 : (if b = c then (1 : ℂ) else 0) * (if a = e then (1 : ℂ) else 0) =
        (if a = e then (1 : ℂ) else 0) * (if b = c then (1 : ℂ) else 0) := mul_comm _ _
    linear_combination (2 : ℂ) * tid - (2 / (N : ℂ)) * e1
