import OMAStatements.S_arxiv_2108_03188_c2
import Mathlib

namespace W2Pleth
open Finset PowerSeries OMA.S_arxiv_2108_03188_c2

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

noncomputable def G (a : R) : PowerSeries R := PowerSeries.mk fun k => a ^ k

theorem G_mul (a : R) : G a * (1 - C a * X) = 1 := by
  ext n
  cases n with
  | zero => simp [G, mul_sub]
  | succ n =>
    rw [mul_sub, mul_one, mul_comm (C a) X, ← mul_assoc, map_sub, coeff_mul_C, coeff_succ_mul_X]
    simp [G, coeff_one, pow_succ]

theorem G_sq (a : R) : G a * G (-a) = (G (a ^ 2)).expand 2 two_ne_zero := by
  have h1 := G_mul a
  have h2 := G_mul (-a)
  have h3 := congrArg (PowerSeries.expand 2 two_ne_zero) (G_mul (a ^ 2))
  rw [map_mul, map_sub, map_mul, map_one, expand_C, expand_X] at h3
  have h4 : (1 - C (a ^ 2) * X ^ 2 : PowerSeries R) = (1 - C a * X) * (1 - C (-a) * X) := by
    simp only [map_pow, map_neg]; ring
  rw [h4] at h3
  calc G a * G (-a) = G a * G (-a) *
        ((G (a ^ 2)).expand 2 two_ne_zero * ((1 - C a * X) * (1 - C (-a) * X))) := by rw [h3, mul_one]
    _ = (G (a ^ 2)).expand 2 two_ne_zero * (G a * (1 - C a * X)) * (G (-a) * (1 - C (-a) * X)) := by ring
    _ = _ := by rw [h1, h2, mul_one, mul_one]

theorem coeff_H (x : ι → R) (n : ℕ) : coeff n (∏ i, G (x i)) = h x n := by
  rw [coeff_prod]; simp [h, mono, G]

theorem h_neg (x : ι → R) (n : ℕ) : h (fun i => - x i) n = (-1) ^ n * h x n := by
  unfold h
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = n := by simpa using (mem_finsuppAntidiag.mp hm).1
  unfold mono
  rw [← this, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [neg_pow]

theorem key (x : ι → R) (m : ℕ) :
    ∑ k ∈ range (2 * m + 1), (-1) ^ k * (h x (2 * m - k) * h x k) = h (fun i => x i ^ 2) m := by
  have e : (∏ i, G (- x i)) * (∏ i, G (x i)) = (∏ i, G (x i ^ 2)).expand 2 two_ne_zero := by
    rw [map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [mul_comm, G_sq]
  have e2 := congrArg (coeff (2 * m)) e
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_expand_mul, coeff_H] at e2
  rw [← e2]
  refine sum_congr rfl fun k _ => ?_
  simp only
  rw [coeff_H (fun i => - x i), coeff_H, h_neg]; ring

theorem alt (c : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (c k - if k = 0 then 0 else c (k - 1)) =
      2 * ∑ k ∈ range n, (-1) ^ k * c k + (-1) ^ n * c n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; simp; ring

theorem tel (c : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (c k - if k = 0 then 0 else c (k - 1)) = c n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; simp

theorem symm_sum (c : ℕ → R) (n : ℕ) (hc : ∀ k ≤ n, c (2 * n - k) = c k) :
    ∑ k ∈ range (2 * n + 1), (-1) ^ k * c k =
      2 * ∑ k ∈ range n, (-1) ^ k * c k + (-1) ^ n * c n := by
  rw [show 2 * n + 1 = (n + 1) + n by ring, sum_range_add, sum_range_succ]
  have : ∑ j ∈ range n, (-1 : R) ^ (n + 1 + j) * c (n + 1 + j) = ∑ k ∈ range n, (-1) ^ k * c k := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    have h1 : n + 1 + (n - 1 - k) = 2 * n - k := by omega
    rw [h1, hc k (by omega)]
    congr 1
    have h2 : 2 * n - k = 2 * (n - k) + k := by omega
    rw [h2, pow_add, pow_mul]; simp
  rw [this]; ring

theorem schur_c (x : ι → R) (n k : ℕ) (hk : k ≤ n) : schur x (2 * n - k) k =
    h x (2 * n - k) * h x k - if k = 0 then 0 else h x (2 * n - (k - 1)) * h x (k - 1) := by
  unfold schur
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · simp
  · rw [show 2 * n - (k - 1) = 2 * n - k + 1 by omega]

theorem sumAll (x : ι → R) (n : ℕ) :
    ∑ k ∈ range (n + 1), schur x (2 * n - k) k = h x n ^ 2 := by
  rw [sum_congr rfl fun k hk => schur_c x n k (by have := mem_range.mp hk; omega)]
  rw [tel (fun k => h x (2 * n - k) * h x k) n, show 2 * n - n = n by omega, sq]

theorem sumAlt (x : ι → R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * schur x (2 * n - k) k = h (fun i => x i ^ 2) n := by
  rw [sum_congr rfl fun k hk => by rw [schur_c x n k (by have := mem_range.mp hk; omega)]]
  rw [alt (fun k => h x (2 * n - k) * h x k) n, ← key, symm_sum]
  intro k hk
  rw [show 2 * n - (2 * n - k) = k by omega, mul_comm]

theorem split (f : ℕ → R) (s : Finset ℕ) :
    2 * (∑ k ∈ s with Even k, f k) = ∑ k ∈ s, f k + ∑ k ∈ s, (-1) ^ k * f k ∧
    2 * (∑ k ∈ s with Odd k, f k) = ∑ k ∈ s, f k - ∑ k ∈ s, (-1) ^ k * f k := by
  rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> refine sum_congr rfl fun k _ => ?_ <;> rcases Nat.even_or_odd k with hk | hk
  · simp [hk, hk.neg_one_pow]; ring
  · simp [hk, hk.neg_one_pow, Nat.not_even_iff_odd.mpr hk]
  · simp [hk, hk.neg_one_pow, Nat.not_odd_iff_even.mpr hk]
  · simp [hk, hk.neg_one_pow]; ring

theorem h_zero (x : ι → R) : h x 0 = 1 := by simp [h, mono]

theorem h_one (x : ι → R) : h x 1 = ∑ i, x i := by
  rw [← coeff_H]
  have : ∀ s : Finset ι, coeff 0 (∏ i ∈ s, G (x i)) = 1 ∧ coeff 1 (∏ i ∈ s, G (x i)) = ∑ i ∈ s, x i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coeff_one]
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, coeff_mul, coeff_mul]
      simp only [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, range_zero, sum_empty]
      simp only [Nat.sub_zero, Nat.sub_self, ih.1, ih.2]
      simp [G, add_comm]
  exact (this univ).2

theorem h_monos (x : ι → R) (n : ℕ) : h (monos x n) 1 = h x n := by
  rw [h_one]; unfold monos h
  exact sum_coe_sort _ (fun m => mono x m)

theorem h_monos_sq (x : ι → R) (n : ℕ) :
    h (fun m => monos x n m ^ 2) 1 = h (fun i => x i ^ 2) n := by
  rw [h_one]; unfold monos h
  rw [sum_coe_sort _ (fun m => mono x m ^ 2)]
  refine sum_congr rfl fun m _ => ?_
  unfold mono
  rw [← prod_pow]
  exact prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]

end W2Pleth

open W2Pleth OMA.S_arxiv_2108_03188_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188_c2.main := by
  intro ι _ _ n x
  have a1 := sumAll x n
  have a2 := sumAlt x n
  obtain ⟨s1, s2⟩ := split (fun k => schur x (2 * n - k) k) (Finset.range (n + 1))
  have b := key (monos x n) 1
  rw [h_monos_sq] at b
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, mul_one, Nat.sub_zero, Nat.sub_self,
    h_zero, Nat.reduceSub, h_monos] at b
  have h2 : (2 : MvPolynomial ι ℤ) ≠ 0 := two_ne_zero
  constructor
  · apply mul_left_cancel₀ h2
    rw [s1, a1, a2]
    simp only [schur, h_zero, if_true]
    linear_combination b
  · apply mul_left_cancel₀ h2
    rw [s2, a1, a2]
    simp only [schur, h_zero, h_monos, one_ne_zero, if_false, Nat.sub_self, Nat.reduceAdd]
    linear_combination -b
