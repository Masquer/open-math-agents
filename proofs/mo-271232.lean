import OMAStatements.S_mo_271232
import Mathlib

namespace OMA.MO271232

open OMA.S_mo_271232

open OMA.S_mo_271232

open MulOpposite
open OMA.S_mo_271232
theorem main' : 
    ∀ (A M : Type) [Ring A] [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (h x y z : A) (d : A →+ M) (P : A → A → A) (L : A → M → M)
    (e : A →+ ℝ) (w : M →+ V),
    Function.Injective (fun m : M => h • m) →
    (∀ m : M, op h • m = h • m) →
    (∀ a b, a * b - b * a = h * P a b) →
    (∀ a m, a • m - op a • m = h • L a m) →
    (∀ a b, d (a * b) = a • d b + op b • d a) →
    (∀ a, d (h * a) = h • d a) →
    (∀ a m, w (a • m) = e a • w m) →
    e h = 0 → (∀ a b, e (P a b) = 0) →
    w (d x) = ![1,0,0] → w (d y) = ![0,1,0] → w (d z) = ![0,0,1] →
    (∀ m : M, ∃ a b c : A, ∃ n : M, m = a • d x + b • d y + c • d z + h • n) →
    (∃ r, P x y = z + h * r) → (∃ r, P y z = x + h * r) →
    (∃ r, P z x = y + h * r) → False
    := by
  intro A M _ _ _ _ _ h x y z d P L e w hinj hcen hP hL hd hdh hw heh heP hwx hwy hwz hspan hxy hyz hzx
  have key : ∀ (R : Type) [Ring R] (X Z : R), Z * Z * Z = 0 → X = Z * (X * Z - Z * X) - (X * Z - Z * X) * Z → X = 0 := by
    intro R _ X Z hZ hD
    have a1 : Z * Z * X * (Z * Z) = 0 := by
      have e2 : Z * Z * (Z * (X * Z - Z * X) - (X * Z - Z * X) * Z) * (Z * Z) = Z * Z * Z * X * (Z * Z * Z) - Z * Z * Z * (Z * X * (Z * Z)) - Z * Z * X * Z * (Z * Z * Z) + Z * Z * Z * X * (Z * Z * Z) := by noncomm_ring
      exact (congrArg (fun W => Z * Z * W * (Z * Z)) hD).trans (e2.trans (by rw [hZ]; simp))
    have a2 : Z * Z * X = 0 := by
      have e2 : Z * Z * (Z * (X * Z - Z * X) - (X * Z - Z * X) * Z) = Z * Z * Z * X * Z - Z * Z * Z * (Z * X) - Z * Z * X * (Z * Z) + Z * Z * Z * X * Z := by noncomm_ring
      exact (congrArg (fun W => Z * Z * W) hD).trans (e2.trans (by rw [hZ, a1]; simp))
    have a3 : X * (Z * Z) = 0 := by
      have e2 : (Z * (X * Z - Z * X) - (X * Z - Z * X) * Z) * (Z * Z) = Z * X * (Z * Z * Z) - Z * Z * X * (Z * Z) - X * Z * (Z * Z * Z) + Z * X * (Z * Z * Z) := by noncomm_ring
      exact (congrArg (fun W => W * (Z * Z)) hD).trans (e2.trans (by rw [hZ, a1]; simp))
    have a4 : Z * X * Z = 0 := by
      have e2 : Z * (Z * (X * Z - Z * X) - (X * Z - Z * X) * Z) * Z = Z * Z * X * (Z * Z) - Z * Z * Z * X * Z - Z * X * (Z * Z * Z) + Z * Z * X * (Z * Z) := by noncomm_ring
      exact (congrArg (fun W => Z * W * Z) hD).trans (e2.trans (by rw [hZ, a1]; simp))
    have e2 : Z * (X * Z - Z * X) - (X * Z - Z * X) * Z = Z * X * Z - Z * Z * X - X * (Z * Z) + Z * X * Z := by noncomm_ring
    exact hD.trans (e2.trans (by rw [a2, a3, a4]; simp))
  have core : ∀ (X Y Z : Matrix (Fin 3) (Fin 3) ℝ), (∀ k l, Z k l = (Y k 0 * X 0 l + Y k 1 * X 1 l + Y k 2 * X 2 l) - (X k 0 * Y 0 l + X k 1 * Y 1 l + X k 2 * Y 2 l)) → (∀ k l, X k l = (Z k 0 * Y 0 l + Z k 1 * Y 1 l + Z k 2 * Y 2 l) - (Y k 0 * Z 0 l + Y k 1 * Z 1 l + Y k 2 * Z 2 l)) → (∀ k l, Y k l = (X k 0 * Z 0 l + X k 1 * Z 1 l + X k 2 * Z 2 l) - (Z k 0 * X 0 l + Z k 1 * X 1 l + Z k 2 * X 2 l)) → X 1 0 - Y 0 0 = 0 → X 1 1 - Y 0 1 = 0 → X 1 2 - Y 0 2 = 1 → Y 2 0 - Z 1 0 = 1 → Y 2 1 - Z 1 1 = 0 → Y 2 2 - Z 1 2 = 0 → Z 0 0 - X 2 0 = 0 → Z 0 1 - X 2 1 = 1 → Z 0 2 - X 2 2 = 0 → False := by
    intro X Y Z hzE hxE hyE t1_0 t1_1 t1_2 t2_0 t2_1 t2_2 t3_0 t3_1 t3_2
    have e1 : Z 0 0 + Z 1 1 + Z 2 2 = 0 := by
      linear_combination hzE 0 0 + hzE 1 1 + hzE 2 2
    have e2 : Z 0 0 * Z 0 0 + Z 0 1 * Z 1 0 + Z 0 2 * Z 2 0 + Z 1 0 * Z 0 1 + Z 1 1 * Z 1 1 + Z 1 2 * Z 2 1 + Z 2 0 * Z 0 2 + Z 2 1 * Z 1 2 + Z 2 2 * Z 2 2 = 0 := by
      linear_combination ((1/3 : ℝ) * Y 1 0 + (1/3 : ℝ) * Z 2 0) * hxE 0 0 + ((-1/3 : ℝ) * X 1 0) * hxE 0 1 + ((-1/3 : ℝ) * X 2 0) * hxE 0 2 + ((-1/3 : ℝ) * X 0 1) * hxE 1 0 + ((1/3 : ℝ) * X 0 0 + (-1/3 : ℝ) * X 1 1 + (1/3 : ℝ) * Y 1 0 + (1/3 : ℝ) * Z 2 0) * hxE 1 1 + ((-1/3 : ℝ) + (-1/3 : ℝ) * X 2 1) * hxE 1 2 + ((-1/3 : ℝ) * X 0 2) * hxE 2 0 + ((1/3 : ℝ) + (-1/3 : ℝ) * X 1 2) * hxE 2 1 + ((1/3 : ℝ) * X 0 0 + (-1/3 : ℝ) * X 2 2 + (1/3 : ℝ) * Y 1 0 + (1/3 : ℝ) * Z 2 0) * hxE 2 2 + ((1/3 : ℝ) * X 0 1 + (-1/3 : ℝ) * Y 0 0 + (1/3 : ℝ) * Y 1 1 + (1/3 : ℝ) * Z 2 1) * hyE 0 0 + ((-1/3 : ℝ) * Y 1 0) * hyE 0 1 + ((1/3 : ℝ) + (-1/3 : ℝ) * Y 2 0) * hyE 0 2 + ((-1/3 : ℝ) * Y 0 1) * hyE 1 0 + ((1/3 : ℝ) * X 0 1 + (1/3 : ℝ) * Z 2 1) * hyE 1 1 + ((-1/3 : ℝ) * Y 2 1) * hyE 1 2 + ((-1/3 : ℝ) + (-1/3 : ℝ) * Y 0 2) * hyE 2 0 + ((-1/3 : ℝ) * Y 1 2) * hyE 2 1 + ((1/3 : ℝ) * X 0 1 + (1/3 : ℝ) * Y 1 1 + (-1/3 : ℝ) * Y 2 2 + (1/3 : ℝ) * Z 2 1) * hyE 2 2 + ((1/3 : ℝ) * X 0 2 + (1/3 : ℝ) * Y 1 2 + (2/3 : ℝ) * Z 0 0 + (1/3 : ℝ) * Z 2 2) * hzE 0 0 + ((-1/3 : ℝ) + (2/3 : ℝ) * Z 1 0) * hzE 0 1 + ((2/3 : ℝ) * Z 2 0) * hzE 0 2 + ((1/3 : ℝ) + (2/3 : ℝ) * Z 0 1) * hzE 1 0 + ((1/3 : ℝ) * X 0 2 + (1/3 : ℝ) * Y 1 2 + (2/3 : ℝ) * Z 1 1 + (1/3 : ℝ) * Z 2 2) * hzE 1 1 + ((2/3 : ℝ) * Z 2 1) * hzE 1 2 + ((2/3 : ℝ) * Z 0 2) * hzE 2 0 + ((2/3 : ℝ) * Z 1 2) * hzE 2 1 + ((1/3 : ℝ) * X 0 2 + (1/3 : ℝ) * Y 1 2 + (1 : ℝ) * Z 2 2) * hzE 2 2 + ((2/3 : ℝ) * X 0 1 + (-1/3 : ℝ) * Y 0 0 + (1/3 : ℝ) * Y 1 1 + (1/3 : ℝ) * Z 2 1) * t1_0 + ((-1/3 : ℝ) * X 0 0 + (1/3 : ℝ) * X 1 1 + (-2/3 : ℝ) * Y 1 0 + (-1/3 : ℝ) * Z 2 0) * t1_1 + ((1/3 : ℝ) * X 2 1 + (-1/3 : ℝ) * Y 2 0) * t1_2 + ((1/3 : ℝ) * Y 0 2 + (-1/3 : ℝ) * Z 0 1) * t2_0 + ((1/3 : ℝ) * X 0 2 + (2/3 : ℝ) * Y 1 2 + (-1/3 : ℝ) * Z 1 1 + (1/3 : ℝ) * Z 2 2) * t2_1 + ((-1/3 : ℝ) * X 0 1 + (-1/3 : ℝ) * Y 1 1 + (1/3 : ℝ) * Y 2 2 + (-2/3 : ℝ) * Z 2 1) * t2_2 + ((-2/3 : ℝ) * X 0 2 + (-1/3 : ℝ) * Y 1 2 + (1/3 : ℝ) * Z 0 0 + (-1/3 : ℝ) * Z 2 2) * t3_0 + ((-1/3 : ℝ) * X 1 2 + (1/3 : ℝ) * Z 1 0) * t3_1 + ((1/3 : ℝ) * X 0 0 + (-1/3 : ℝ) * X 2 2 + (1/3 : ℝ) * Y 1 0 + (2/3 : ℝ) * Z 2 0) * t3_2
    have e3 : Z 0 0 * Z 0 0 * Z 0 0 + Z 0 0 * Z 0 1 * Z 1 0 + Z 0 0 * Z 0 2 * Z 2 0 + Z 0 1 * Z 1 0 * Z 0 0 + Z 0 1 * Z 1 1 * Z 1 0 + Z 0 1 * Z 1 2 * Z 2 0 + Z 0 2 * Z 2 0 * Z 0 0 + Z 0 2 * Z 2 1 * Z 1 0 + Z 0 2 * Z 2 2 * Z 2 0 + Z 1 0 * Z 0 0 * Z 0 1 + Z 1 0 * Z 0 1 * Z 1 1 + Z 1 0 * Z 0 2 * Z 2 1 + Z 1 1 * Z 1 0 * Z 0 1 + Z 1 1 * Z 1 1 * Z 1 1 + Z 1 1 * Z 1 2 * Z 2 1 + Z 1 2 * Z 2 0 * Z 0 1 + Z 1 2 * Z 2 1 * Z 1 1 + Z 1 2 * Z 2 2 * Z 2 1 + Z 2 0 * Z 0 0 * Z 0 2 + Z 2 0 * Z 0 1 * Z 1 2 + Z 2 0 * Z 0 2 * Z 2 2 + Z 2 1 * Z 1 0 * Z 0 2 + Z 2 1 * Z 1 1 * Z 1 2 + Z 2 1 * Z 1 2 * Z 2 2 + Z 2 2 * Z 2 0 * Z 0 2 + Z 2 2 * Z 2 1 * Z 1 2 + Z 2 2 * Z 2 2 * Z 2 2 = 0 := by
      linear_combination ((-2 : ℝ) * Y 0 0 * Z 0 0 + (-1 : ℝ) * Y 0 1 * Z 1 0 + (-1 : ℝ) * Y 0 2 * Z 2 0 + (-1 : ℝ) * Y 1 0 * Z 0 1 + (-1 : ℝ) * Y 2 0 * Z 0 2) * hyE 0 0 + ((-1 : ℝ) * Y 0 0 * Z 1 0 + (-1 : ℝ) * Y 1 0 * Z 0 0 + (-1 : ℝ) * Y 1 0 * Z 1 1 + (-1 : ℝ) * Y 1 1 * Z 1 0 + (-1 : ℝ) * Y 1 2 * Z 2 0 + (-1 : ℝ) * Y 2 0 * Z 1 2) * hyE 0 1 + ((-1 : ℝ) * Y 0 0 * Z 2 0 + (-1 : ℝ) * Y 1 0 * Z 2 1 + (-1 : ℝ) * Y 2 0 * Z 0 0 + (-1 : ℝ) * Y 2 0 * Z 2 2 + (-1 : ℝ) * Y 2 1 * Z 1 0 + (-1 : ℝ) * Y 2 2 * Z 2 0) * hyE 0 2 + ((-1 : ℝ) * Y 0 0 * Z 0 1 + (-1 : ℝ) * Y 0 1 * Z 0 0 + (-1 : ℝ) * Y 0 1 * Z 1 1 + (-1 : ℝ) * Y 0 2 * Z 2 1 + (-1 : ℝ) * Y 1 1 * Z 0 1 + (-1 : ℝ) * Y 2 1 * Z 0 2) * hyE 1 0 + ((-1 : ℝ) * Y 0 1 * Z 1 0 + (-1 : ℝ) * Y 1 0 * Z 0 1 + (-2 : ℝ) * Y 1 1 * Z 1 1 + (-1 : ℝ) * Y 1 2 * Z 2 1 + (-1 : ℝ) * Y 2 1 * Z 1 2) * hyE 1 1 + ((-1 : ℝ) * Y 0 1 * Z 2 0 + (-1 : ℝ) * Y 1 1 * Z 2 1 + (-1 : ℝ) * Y 2 0 * Z 0 1 + (-1 : ℝ) * Y 2 1 * Z 1 1 + (-1 : ℝ) * Y 2 1 * Z 2 2 + (-1 : ℝ) * Y 2 2 * Z 2 1) * hyE 1 2 + ((-1 : ℝ) * Y 0 0 * Z 0 2 + (-1 : ℝ) * Y 0 1 * Z 1 2 + (-1 : ℝ) * Y 0 2 * Z 0 0 + (-1 : ℝ) * Y 0 2 * Z 2 2 + (-1 : ℝ) * Y 1 2 * Z 0 1 + (-1 : ℝ) * Y 2 2 * Z 0 2) * hyE 2 0 + ((-1 : ℝ) * Y 0 2 * Z 1 0 + (-1 : ℝ) * Y 1 0 * Z 0 2 + (-1 : ℝ) * Y 1 1 * Z 1 2 + (-1 : ℝ) * Y 1 2 * Z 1 1 + (-1 : ℝ) * Y 1 2 * Z 2 2 + (-1 : ℝ) * Y 2 2 * Z 1 2) * hyE 2 1 + ((-1 : ℝ) * Y 0 2 * Z 2 0 + (-1 : ℝ) * Y 1 2 * Z 2 1 + (-1 : ℝ) * Y 2 0 * Z 0 2 + (-1 : ℝ) * Y 2 1 * Z 1 2 + (-2 : ℝ) * Y 2 2 * Z 2 2) * hyE 2 2 + ((2 : ℝ) * Y 0 0 * Y 0 0 + (2 : ℝ) * Y 0 1 * Y 1 0 + (2 : ℝ) * Y 0 2 * Y 2 0 + (1 : ℝ) * Z 0 0 * Z 0 0 + (1 : ℝ) * Z 0 1 * Z 1 0 + (1 : ℝ) * Z 0 2 * Z 2 0) * hzE 0 0 + ((2 : ℝ) * Y 0 0 * Y 1 0 + (2 : ℝ) * Y 1 0 * Y 1 1 + (2 : ℝ) * Y 1 2 * Y 2 0 + (1 : ℝ) * Z 0 0 * Z 1 0 + (1 : ℝ) * Z 1 0 * Z 1 1 + (1 : ℝ) * Z 1 2 * Z 2 0) * hzE 0 1 + ((2 : ℝ) * Y 0 0 * Y 2 0 + (2 : ℝ) * Y 1 0 * Y 2 1 + (2 : ℝ) * Y 2 0 * Y 2 2 + (1 : ℝ) * Z 0 0 * Z 2 0 + (1 : ℝ) * Z 1 0 * Z 2 1 + (1 : ℝ) * Z 2 0 * Z 2 2) * hzE 0 2 + ((2 : ℝ) * Y 0 0 * Y 0 1 + (2 : ℝ) * Y 0 1 * Y 1 1 + (2 : ℝ) * Y 0 2 * Y 2 1 + (1 : ℝ) * Z 0 0 * Z 0 1 + (1 : ℝ) * Z 0 1 * Z 1 1 + (1 : ℝ) * Z 0 2 * Z 2 1) * hzE 1 0 + ((2 : ℝ) * Y 0 1 * Y 1 0 + (2 : ℝ) * Y 1 1 * Y 1 1 + (2 : ℝ) * Y 1 2 * Y 2 1 + (1 : ℝ) * Z 0 1 * Z 1 0 + (1 : ℝ) * Z 1 1 * Z 1 1 + (1 : ℝ) * Z 1 2 * Z 2 1) * hzE 1 1 + ((2 : ℝ) * Y 0 1 * Y 2 0 + (2 : ℝ) * Y 1 1 * Y 2 1 + (2 : ℝ) * Y 2 1 * Y 2 2 + (1 : ℝ) * Z 0 1 * Z 2 0 + (1 : ℝ) * Z 1 1 * Z 2 1 + (1 : ℝ) * Z 2 1 * Z 2 2) * hzE 1 2 + ((2 : ℝ) * Y 0 0 * Y 0 2 + (2 : ℝ) * Y 0 1 * Y 1 2 + (2 : ℝ) * Y 0 2 * Y 2 2 + (1 : ℝ) * Z 0 0 * Z 0 2 + (1 : ℝ) * Z 0 1 * Z 1 2 + (1 : ℝ) * Z 0 2 * Z 2 2) * hzE 2 0 + ((2 : ℝ) * Y 0 2 * Y 1 0 + (2 : ℝ) * Y 1 1 * Y 1 2 + (2 : ℝ) * Y 1 2 * Y 2 2 + (1 : ℝ) * Z 0 2 * Z 1 0 + (1 : ℝ) * Z 1 1 * Z 1 2 + (1 : ℝ) * Z 1 2 * Z 2 2) * hzE 2 1 + ((2 : ℝ) * Y 0 2 * Y 2 0 + (2 : ℝ) * Y 1 2 * Y 2 1 + (2 : ℝ) * Y 2 2 * Y 2 2 + (1 : ℝ) * Z 0 2 * Z 2 0 + (1 : ℝ) * Z 1 2 * Z 2 1 + (1 : ℝ) * Z 2 2 * Z 2 2) * hzE 2 2
    have c00 : (Z * Z * Z) 0 0 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((2/3 : ℝ) * Z 0 0 * Z 0 0 + (-1/6 : ℝ) * Z 0 0 * Z 1 1 + (-1/6 : ℝ) * Z 0 0 * Z 2 2 + (1 : ℝ) * Z 0 1 * Z 1 0 + (1 : ℝ) * Z 0 2 * Z 2 0 + (1/6 : ℝ) * Z 1 1 * Z 1 1 + (1/3 : ℝ) * Z 1 1 * Z 2 2 + (1/6 : ℝ) * Z 2 2 * Z 2 2) * e1 + ((-1/2 : ℝ) * Z 1 1 + (-1/2 : ℝ) * Z 2 2) * e2 + ((1/3 : ℝ)) * e3
    have c01 : (Z * Z * Z) 0 1 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((1/2 : ℝ) * Z 0 0 * Z 0 1 + (1/2 : ℝ) * Z 0 1 * Z 1 1 + (-1/2 : ℝ) * Z 0 1 * Z 2 2 + (1 : ℝ) * Z 0 2 * Z 2 1) * e1 + ((1/2 : ℝ) * Z 0 1) * e2 + (0) * e3
    have c02 : (Z * Z * Z) 0 2 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((1/2 : ℝ) * Z 0 0 * Z 0 2 + (1 : ℝ) * Z 0 1 * Z 1 2 + (-1/2 : ℝ) * Z 0 2 * Z 1 1 + (1/2 : ℝ) * Z 0 2 * Z 2 2) * e1 + ((1/2 : ℝ) * Z 0 2) * e2 + (0) * e3
    have c10 : (Z * Z * Z) 1 0 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((1/2 : ℝ) * Z 0 0 * Z 1 0 + (1/2 : ℝ) * Z 1 0 * Z 1 1 + (-1/2 : ℝ) * Z 1 0 * Z 2 2 + (1 : ℝ) * Z 1 2 * Z 2 0) * e1 + ((1/2 : ℝ) * Z 1 0) * e2 + (0) * e3
    have c11 : (Z * Z * Z) 1 1 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((1/6 : ℝ) * Z 0 0 * Z 0 0 + (-1/6 : ℝ) * Z 0 0 * Z 1 1 + (1/3 : ℝ) * Z 0 0 * Z 2 2 + (1 : ℝ) * Z 0 1 * Z 1 0 + (2/3 : ℝ) * Z 1 1 * Z 1 1 + (-1/6 : ℝ) * Z 1 1 * Z 2 2 + (1 : ℝ) * Z 1 2 * Z 2 1 + (1/6 : ℝ) * Z 2 2 * Z 2 2) * e1 + ((-1/2 : ℝ) * Z 0 0 + (-1/2 : ℝ) * Z 2 2) * e2 + ((1/3 : ℝ)) * e3
    have c12 : (Z * Z * Z) 1 2 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((-1/2 : ℝ) * Z 0 0 * Z 1 2 + (1 : ℝ) * Z 0 2 * Z 1 0 + (1/2 : ℝ) * Z 1 1 * Z 1 2 + (1/2 : ℝ) * Z 1 2 * Z 2 2) * e1 + ((1/2 : ℝ) * Z 1 2) * e2 + (0) * e3
    have c20 : (Z * Z * Z) 2 0 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((1/2 : ℝ) * Z 0 0 * Z 2 0 + (1 : ℝ) * Z 1 0 * Z 2 1 + (-1/2 : ℝ) * Z 1 1 * Z 2 0 + (1/2 : ℝ) * Z 2 0 * Z 2 2) * e1 + ((1/2 : ℝ) * Z 2 0) * e2 + (0) * e3
    have c21 : (Z * Z * Z) 2 1 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((-1/2 : ℝ) * Z 0 0 * Z 2 1 + (1 : ℝ) * Z 0 1 * Z 2 0 + (1/2 : ℝ) * Z 1 1 * Z 2 1 + (1/2 : ℝ) * Z 2 1 * Z 2 2) * e1 + ((1/2 : ℝ) * Z 2 1) * e2 + (0) * e3
    have c22 : (Z * Z * Z) 2 2 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination ((1/6 : ℝ) * Z 0 0 * Z 0 0 + (1/3 : ℝ) * Z 0 0 * Z 1 1 + (-1/6 : ℝ) * Z 0 0 * Z 2 2 + (1 : ℝ) * Z 0 2 * Z 2 0 + (1/6 : ℝ) * Z 1 1 * Z 1 1 + (-1/6 : ℝ) * Z 1 1 * Z 2 2 + (1 : ℝ) * Z 1 2 * Z 2 1 + (2/3 : ℝ) * Z 2 2 * Z 2 2) * e1 + ((-1/2 : ℝ) * Z 0 0 + (-1/2 : ℝ) * Z 1 1) * e2 + ((1/3 : ℝ)) * e3
    have hZ3 : Z * Z * Z = 0 := by
      ext i j
      fin_cases i <;> fin_cases j
      exacts [c00, c01, c02, c10, c11, c12, c20, c21, c22]
    have hx : X = Z * Y - Y * Z := by
      ext k l
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
      exact hxE k l
    have hy : Y = X * Z - Z * X := by
      ext k l
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
      exact hyE k l
    have hD : X = Z * (X * Z - Z * X) - (X * Z - Z * X) * Z := by
      rw [← hy]
      exact hx
    have hX0 : X = 0 := key _ X Z hZ3 hD
    have hY0 : Y = 0 := by
      rw [hy, hX0]
      simp
    rw [hX0, hY0] at t1_2
    simp at t1_2
  have hinj2 : ∀ m n : M, h • m = h • n → m = n := fun m n hmn => hinj hmn
  have hc : ∀ (b : A) (m : M), b • h • m = h • b • m := by
    intro b m
    rw [← hcen m, smul_comm b (op h) m]
    exact hcen (b • m)
  have hco : ∀ (b : A) (m : M), op b • h • m = h • op b • m := fun b m => (smul_comm h (op b) m).symm
  have hLadd : ∀ (a : A) (m n : M), L a (m + n) = L a m + L a n := by
    intro a m n
    apply hinj2
    rw [smul_add, ← hL a (m + n), ← hL a m, ← hL a n, smul_add, smul_add]
    abel
  have hLsm : ∀ (a b : A) (m : M), L a (b • m) = P a b • m + b • L a m := by
    intro a b m
    apply hinj2
    rw [smul_add, ← hL a (b • m), ← hc b (L a m), ← hL a m, smul_sub, ← mul_smul h (P a b) m, ← hP a b, sub_smul, mul_smul, mul_smul, smul_comm b (op a) m]
    abel
  have hLh : ∀ (a : A) (n : M), L a (h • n) = h • L a n := by
    intro a n
    apply hinj2
    rw [← hL a (h • n), ← hL a n, smul_sub, hc a n, hco a n]
  have hwh : ∀ m : M, w (h • m) = 0 := by
    intro m
    rw [hw, heh, zero_smul]
  have hwL : ∀ (a b : A) (m : M), w (L a (b • m)) = e b • w (L a m) := by
    intro a b m
    rw [hLsm, map_add w, hw, hw, heP, zero_smul, zero_add]
  have hG : ∀ (a : A) (m : M) (j : Fin 3), w (L a m) j = w m 0 * w (L a (d x)) j + w m 1 * w (L a (d y)) j + w m 2 * w (L a (d z)) j := by
    intro a m j
    obtain ⟨a1, b1, c1, n, hm⟩ := hspan m
    have hv : w m = ![e a1, e b1, e c1] := by
      rw [hm, map_add w, map_add w, map_add w, hw, hw, hw, hwh, hwx, hwy, hwz, add_zero]
      funext i
      fin_cases i <;> simp
    have hLm : w (L a m) = e a1 • w (L a (d x)) + e b1 • w (L a (d y)) + e c1 • w (L a (d z)) := by
      rw [hm, hLadd, hLadd, hLadd, map_add w, map_add w, map_add w, hwL, hwL, hwL, hLh, hwh, add_zero]
    have h0 : w m 0 = e a1 := congrFun hv 0
    have h1 : w m 1 = e b1 := congrFun hv 1
    have h2 : w m 2 = e c1 := congrFun hv 2
    simp only [hLm, h0, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hT : ∀ a b : A, L a (d b) - L b (d a) = d (P a b) := by
    intro a b
    apply hinj2
    rw [smul_sub, ← hL a (d b), ← hL b (d a), ← hdh (P a b), ← hP a b, map_sub d, hd a b, hd b a]
    abel
  have hTw : ∀ (a b c r : A), P a b = c + h * r → w (L a (d b)) - w (L b (d a)) = w (d c) := by
    intro a b c r hr
    rw [← map_sub w, hT, hr, map_add d, hdh, map_add w, hwh, add_zero]
  have hLhm : ∀ (c : A) (m : M), L (h * c) m = h • L c m := by
    intro c m
    apply hinj2
    rw [← hL (h * c) m, ← hL c m, smul_sub, mul_smul, op_mul, mul_smul, hcen m, hco c m]
  have hLadd1 : ∀ (a b : A) (m : M), L (a + b) m = L a m + L b m := by
    intro a b m
    apply hinj2
    rw [smul_add, ← hL (a + b) m, ← hL a m, ← hL b m, op_add, add_smul, add_smul]
    abel
  have hcomm : ∀ (a b : A) (m : M), L a (L b m) - L b (L a m) = L (P a b) m := by
    intro a b m
    apply hinj2
    apply hinj2
    rw [smul_sub, smul_sub, ← hL a (L b m), ← hL b (L a m), smul_sub, smul_sub, ← hc a (L b m), ← hco a (L b m), ← hc b (L a m), ← hco b (L a m), ← hL b m, ← hL a m, ← hLhm (P a b) m, ← hL (h * P a b) m, ← hP a b]
    simp only [smul_sub, sub_smul, mul_smul, op_sub, op_mul]
    rw [smul_comm a (op b) m, smul_comm b (op a) m]
    abel
  have hK : ∀ (a b c r : A), P a b = c + h * r → ∀ m : M, w (L a (L b m)) - w (L b (L a m)) = w (L c m) := by
    intro a b c r hr m
    rw [← map_sub w, hcomm, hr, hLadd1, hLhm, map_add w, hwh, add_zero]
  have hrow : ∀ (a b c : A) (m : M) (j : Fin 3), (∀ n : M, w (L a (L b n)) - w (L b (L a n)) = w (L c n)) → w (L c m) j = (w (L b m) 0 * w (L a (d x)) j + w (L b m) 1 * w (L a (d y)) j + w (L b m) 2 * w (L a (d z)) j) - (w (L a m) 0 * w (L b (d x)) j + w (L a m) 1 * w (L b (d y)) j + w (L a m) 2 * w (L b (d z)) j) := by
    intro a b c m j hk
    rw [← hG a (L b m) j, ← hG b (L a m) j]
    exact (congrFun (hk m) j).symm
  obtain ⟨r1, hr1⟩ := hxy
  obtain ⟨r2, hr2⟩ := hyz
  obtain ⟨r3, hr3⟩ := hzx
  have T1 : w (L x (d y)) - w (L y (d x)) = ![0, 0, 1] := (hTw x y z r1 hr1).trans hwz
  have T2 : w (L y (d z)) - w (L z (d y)) = ![1, 0, 0] := (hTw y z x r2 hr2).trans hwx
  have T3 : w (L z (d x)) - w (L x (d z)) = ![0, 1, 0] := (hTw z x y r3 hr3).trans hwy
  have K1 := hK x y z r1 hr1
  have K2 := hK y z x r2 hr2
  have K3 := hK z x y r3 hr3
  refine core (Matrix.of ![w (L x (d x)), w (L x (d y)), w (L x (d z))]) (Matrix.of ![w (L y (d x)), w (L y (d y)), w (L y (d z))]) (Matrix.of ![w (L z (d x)), w (L z (d y)), w (L z (d z))]) ?_ ?_ ?_ (congrFun T1 0) (congrFun T1 1) (congrFun T1 2) (congrFun T2 0) (congrFun T2 1) (congrFun T2 2) (congrFun T3 0) (congrFun T3 1) (congrFun T3 2)
  · intro k l
    fin_cases k
    exacts [hrow x y z (d x) l K1, hrow x y z (d y) l K1, hrow x y z (d z) l K1]
  · intro k l
    fin_cases k
    exacts [hrow y z x (d x) l K2, hrow y z x (d y) l K2, hrow y z x (d z) l K2]
  · intro k l
    fin_cases k
    exacts [hrow z x y (d x) l K3, hrow z x y (d y) l K3, hrow z x y (d z) l K3]

end OMA.MO271232

theorem OMA.solution : type_of% @OMA.S_mo_271232.main := by
  exact OMA.MO271232.main'
