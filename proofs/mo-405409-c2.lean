import OMAStatements.S_mo_405409_c2
import Mathlib

namespace W4P405409

open Finset

/-- The permanent and the determinant of an integer matrix differ by an even number. -/
lemma perm_sub_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : 2 ∣ A.permanent - A.det := by
  rw [Matrix.permanent, Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      sub_neg_eq_add]
    exact ⟨∏ i, A (σ i) i, by ring⟩

lemma two_dvd_sub_abs (x : ℤ) : 2 ∣ x - |x| := by
  rcases abs_choice x with h | h
  · simp [h]
  · rw [h]; exact ⟨x, by ring⟩

lemma perm_sub_abs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    2 ∣ A.permanent - (Matrix.of fun i j => |A i j|).permanent := by
  rw [Matrix.permanent, Matrix.permanent, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun σ _ => ?_
  simp only [Matrix.of_apply]
  rw [← Finset.abs_prod]
  exact two_dvd_sub_abs _

lemma abs_perm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    |A.permanent| ≤ (Matrix.of fun i j => |A i j|).permanent := by
  rw [Matrix.permanent, Matrix.permanent]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  rw [Finset.abs_prod]

lemma abs_perm_count {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1 ∨ A i j = 0) :
    (Matrix.of fun i j => |A i j|).permanent =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, A (σ i) i ≠ 0).card : ℤ) := by
  rw [Matrix.permanent, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ => ?_
    rcases hA (σ i) i with h1 | h1 | h1
    · simp [h1]
    · simp [h1]
    · exact absurd h1 (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end W4P405409

theorem OMA.solution : type_of% @OMA.S_mo_405409_c2.main := by
  intro n A hA
  refine ⟨W4P405409.perm_sub_det A, W4P405409.perm_sub_abs A, W4P405409.abs_perm_le A,
    W4P405409.abs_perm_count A hA, ?_⟩
  intro hodd hzero
  have h := W4P405409.perm_sub_det A
  rw [hzero, zero_sub, dvd_neg] at h
  exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
