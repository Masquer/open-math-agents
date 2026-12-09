import OMAStatements.S_mo_437908
import Mathlib

namespace OMA.MO437908

open OMA.S_mo_437908
open scoped Matrix.Norms.Operator

theorem norm2 (A : Mat) : ‖A‖ = max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hu, Finset.sup_insert, Finset.sup_singleton, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  simp

theorem norm_lit (x y z w : ℂ) : ‖(!![x, y; z, w] : Mat)‖ = max (‖x‖ + ‖y‖) (‖z‖ + ‖w‖) := by
  rw [norm2]
  simp

theorem conj_entry (p u : Mat) (w0 w1 : ℂ) (i j : Fin 2) :
    (p * !![w0, w1; 0, 0] * u) i j = p i 0 * (w0 * u 0 j + w1 * u 1 j) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem conj_norm (p u : Mat) (w0 w1 : ℂ) :
    ‖p * !![w0, w1; 0, 0] * u‖ = max ‖p 0 0‖ ‖p 1 0‖ *
      (‖w0 * u 0 0 + w1 * u 1 0‖ + ‖w0 * u 0 1 + w1 * u 1 1‖) := by
  rw [norm2, conj_entry, conj_entry, conj_entry, conj_entry, norm_mul, norm_mul, norm_mul, norm_mul,
    ← mul_add, ← mul_add, max_mul_of_nonneg _ _ (by positivity)]

theorem row_norm (w0 w1 : ℂ) : ‖(!![w0, w1; 0, 0] : Mat)‖ = ‖w0‖ + ‖w1‖ := by
  rw [norm_lit, norm_zero, add_zero]
  exact max_eq_left (by positivity)

theorem quasi_eq (u : Matˣ) (hq : quasi u) (w0 w1 : ℂ) :
    max ‖((u⁻¹ : Matˣ) : Mat) 0 0‖ ‖((u⁻¹ : Matˣ) : Mat) 1 0‖ *
      (‖w0 * (u : Mat) 0 0 + w1 * (u : Mat) 1 0‖ + ‖w0 * (u : Mat) 0 1 + w1 * (u : Mat) 1 1‖) =
      ‖w0‖ + ‖w1‖ := by
  have h := hq !![w0, w1; 0, 0]
  rw [conj_norm, row_norm] at h
  exact h

theorem col (u : Matˣ) (hq : quasi u) : (u : Mat) 0 0 = 0 ∨ (u : Mat) 1 0 = 0 := by
  have hm : 0 < max ‖((u⁻¹ : Matˣ) : Mat) 0 0‖ ‖((u⁻¹ : Matˣ) : Mat) 1 0‖ := by
    by_contra hle
    push_neg at hle
    have h00 : ((u⁻¹ : Matˣ) : Mat) 0 0 = 0 :=
      norm_le_zero_iff.mp (le_trans (le_max_left _ _) hle)
    have h10 : ((u⁻¹ : Matˣ) : Mat) 1 0 = 0 :=
      norm_le_zero_iff.mp (le_trans (le_max_right _ _) hle)
    have h1 : ((u : Mat) * ((u⁻¹ : Matˣ) : Mat)) 0 0 = 1 := by simp
    rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h10] at h1
    simp at h1
  have e1 := quasi_eq u hq 1 0
  have e2 := quasi_eq u hq 0 1
  have e3 := quasi_eq u hq 1 1
  have e4 := quasi_eq u hq 1 (-1)
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = max ‖((u⁻¹ : Matˣ) : Mat) 0 0‖ ‖((u⁻¹ : Matˣ) : Mat) 1 0‖ :=
    ⟨_, rfl⟩
  rw [← hmdef] at hm e1 e2 e3 e4
  simp only [one_mul, zero_mul, add_zero, zero_add, norm_one, norm_zero, norm_neg, neg_mul,
    ← sub_eq_add_neg] at e1 e2 e3 e4
  have t1 := norm_add_le ((u : Mat) 0 0) ((u : Mat) 1 0)
  have t2 := norm_add_le ((u : Mat) 0 1) ((u : Mat) 1 1)
  have t3 := norm_sub_le ((u : Mat) 0 0) ((u : Mat) 1 0)
  have t4 := norm_sub_le ((u : Mat) 0 1) ((u : Mat) 1 1)
  have s3 : ‖(u : Mat) 0 0 + (u : Mat) 1 0‖ + ‖(u : Mat) 0 1 + (u : Mat) 1 1‖ =
      (‖(u : Mat) 0 0‖ + ‖(u : Mat) 0 1‖) + (‖(u : Mat) 1 0‖ + ‖(u : Mat) 1 1‖) := by
    apply mul_left_cancel₀ (ne_of_gt hm)
    rw [mul_add]
    linarith
  have s4 : ‖(u : Mat) 0 0 - (u : Mat) 1 0‖ + ‖(u : Mat) 0 1 - (u : Mat) 1 1‖ =
      (‖(u : Mat) 0 0‖ + ‖(u : Mat) 0 1‖) + (‖(u : Mat) 1 0‖ + ‖(u : Mat) 1 1‖) := by
    apply mul_left_cancel₀ (ne_of_gt hm)
    rw [mul_add]
    linarith
  have p1 : ‖(u : Mat) 0 0 + (u : Mat) 1 0‖ = ‖(u : Mat) 0 0‖ + ‖(u : Mat) 1 0‖ := by linarith
  have p2 : ‖(u : Mat) 0 0 - (u : Mat) 1 0‖ = ‖(u : Mat) 0 0‖ + ‖(u : Mat) 1 0‖ := by linarith
  have par := parallelogram_law_with_norm ℂ ((u : Mat) 0 0) ((u : Mat) 1 0)
  rw [p1, p2] at par
  have hprod : ‖(u : Mat) 0 0‖ * ‖(u : Mat) 1 0‖ = 0 := by linear_combination (1 / 4 : ℝ) * par
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (norm_eq_zero.mp h)
  · exact Or.inr (norm_eq_zero.mp h)

theorem e_ne (u : Matˣ) (hq : quasi u) : ‖(u : Mat) 0 0‖ - ‖(u : Mat) 1 0‖ ≠ 0 := by
  have h1 : (((u⁻¹ : Matˣ) : Mat) * (u : Mat)) 0 0 = 1 := by simp
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
  intro heq
  rcases col u hq with h | h
  · rw [h] at h1 heq
    have hc : (u : Mat) 1 0 ≠ 0 := by
      intro h0
      rw [h0] at h1
      simp at h1
    have hpos := norm_pos_iff.mpr hc
    rw [norm_zero] at heq
    linarith
  · rw [h] at h1 heq
    have hc : (u : Mat) 0 0 ≠ 0 := by
      intro h0
      rw [h0] at h1
      simp at h1
    have hpos := norm_pos_iff.mpr hc
    rw [norm_zero] at heq
    linarith

theorem quasi_one : quasi (1 : Matˣ) := by
  intro a
  simp

noncomputable def γ (s : ℝ) : Matˣ :=
  ⟨!![1 - (s : ℂ) ^ 2, (s : ℂ) ^ 3 - 2 * s; (s : ℂ), 1 - (s : ℂ) ^ 2],
   !![1 - (s : ℂ) ^ 2, 2 * s - (s : ℂ) ^ 3; -(s : ℂ), 1 - (s : ℂ) ^ 2],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring,
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩

theorem γ_cont : Continuous γ := by
  rw [Units.continuous_iff]
  constructor
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ] <;> fun_prop
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ] <;> fun_prop

theorem γ_zero : γ 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ]

theorem γ_one_val : ((γ 1 : Matˣ) : Mat) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ] <;> norm_num

theorem γ_one_inv : (((γ 1)⁻¹ : Matˣ) : Mat) = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ] <;> norm_num

theorem quasi_γ1 : quasi (γ 1) := by
  intro a
  have hE : (!![0, 1; -1, 0] : Mat) * a * !![0, -1; 1, 0] = !![a 1 1, -a 1 0; -a 0 1, a 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have key : ∀ x y z w : ℝ, max (x + y) (z + w) = max (w + z) (y + x) := fun x y z w => by
    rw [max_comm, add_comm w z, add_comm y x]
  rw [γ_one_val, γ_one_inv, hE, norm_lit, norm2 a, norm_neg, norm_neg]
  exact key _ _ _ _

theorem main' : ¬ ∃ H : unitInterval × Matˣ → Matˣ,
      Continuous H ∧
      (∀ u, H (0, u) = u) ∧
      (∀ u, quasi (H (1, u))) ∧
      (∀ t u, quasi u → H (t, u) = u) := by
  rintro ⟨H, hc, _, h1, hfix⟩
  have hφ : Continuous (fun s : ℝ =>
      ‖((H (1, γ s) : Matˣ) : Mat) 0 0‖ - ‖((H (1, γ s) : Matˣ) : Mat) 1 0‖) := by
    have hH : Continuous (fun s : ℝ => H (1, γ s)) :=
      hc.comp (Continuous.prodMk continuous_const γ_cont)
    have hv : Continuous (fun s : ℝ => ((H (1, γ s) : Matˣ) : Mat)) := Units.continuous_val.comp hH
    exact ((hv.matrix_elem 0 0).norm).sub ((hv.matrix_elem 1 0).norm)
  have h0 : H (1, γ 0) = γ 0 := hfix 1 (γ 0) (by rw [γ_zero]; exact quasi_one)
  have h1' : H (1, γ 1) = γ 1 := hfix 1 (γ 1) quasi_γ1
  have hmem := intermediate_value_Icc' (zero_le_one' ℝ) hφ.continuousOn
  have hz : (0 : ℝ) ∈ Set.Icc
      (‖((H (1, γ 1) : Matˣ) : Mat) 0 0‖ - ‖((H (1, γ 1) : Matˣ) : Mat) 1 0‖)
      (‖((H (1, γ 0) : Matˣ) : Mat) 0 0‖ - ‖((H (1, γ 0) : Matˣ) : Mat) 1 0‖) := by
    rw [h0, h1', γ_one_val, γ_zero]
    simp
  obtain ⟨s, _, hs⟩ := hmem hz
  exact e_ne (H (1, γ s)) (h1 (γ s)) hs

end OMA.MO437908

theorem OMA.solution : type_of% @OMA.S_mo_437908.main := by
  exact OMA.MO437908.main'
