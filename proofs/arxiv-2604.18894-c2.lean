import OMAStatements.S_arxiv_2604_18894_c2
import Mathlib

namespace L18894

open OMA.S_arxiv_2604_18894_c2

lemma act0 (v : Fin 4 → ℝ) : act (sref 0) v = ![v 1, v 0, v 2, v 3] := by
  funext k; fin_cases k <;> rfl

lemma act1 (v : Fin 4 → ℝ) : act (sref 1) v = ![v 0, v 2, v 1, v 3] := by
  funext k; fin_cases k <;> rfl

lemma act2 (v : Fin 4 → ℝ) : act (sref 2) v = ![v 0, v 1, v 3, v 2] := by
  funext k; fin_cases k <;> rfl

lemma bvec_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (hd : ∀ i, A i i = 1)
    (hl : ∀ i j, j < i → A i j = 0) :
    bvec A 0 = ![-1, 1, 0, 0] ∧ bvec A 1 = ![-1 - A 0 1, A 0 1, 1, 0] ∧
    bvec A 2 = ![-1 - A 1 2 - A 0 2, A 0 2, A 1 2, 1] := by
  have h00 := hd 0
  have h11 := hd 1
  have h22 := hd 2
  have h10 := hl 1 0 (by decide)
  have h20 := hl 2 0 (by decide)
  have h21 := hl 2 1 (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;>
    simp [bvec, poly, Fin.sum_univ_three, Pi.single_apply, h00, h11, h22, h10, h20, h21] <;> ring

lemma solveP (x y z p0 p1 p2 : ℝ) (v : Fin 4 → ℝ)
    (h : v = p0 • ![-1, 1, 0, 0] + p1 • ![-1 - x, x, 1, 0] + p2 • ![-1 - y - z, z, y, 1]) :
    p2 = v 3 ∧ p1 = v 2 - y * v 3 ∧ p0 = v 1 - x * (v 2 - y * v 3) - z * v 3 := by
  subst h
  simp
  refine ⟨?_, ?_⟩ <;> ring

lemma constr (A : Matrix (Fin 3) (Fin 3) ℝ) (hd : ∀ i, A i i = 1)
    (hl : ∀ i j, j < i → A i j = 0) (s : Fin 3) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (he : ∀ j, bvec A j + act (sref s) (bvec A j) = ∑ k, P k j • bvec A k) (j : Fin 3) :
    P 2 j = (bvec A j + act (sref s) (bvec A j)) 3 ∧
    P 1 j = (bvec A j + act (sref s) (bvec A j)) 2 - A 1 2 * (bvec A j + act (sref s) (bvec A j)) 3 ∧
    P 0 j = (bvec A j + act (sref s) (bvec A j)) 1 -
      A 0 1 * ((bvec A j + act (sref s) (bvec A j)) 2 -
        A 1 2 * (bvec A j + act (sref s) (bvec A j)) 3) -
      A 0 2 * (bvec A j + act (sref s) (bvec A j)) 3 := by
  obtain ⟨b0, b1, b2⟩ := bvec_eq A hd hl
  apply solveP
  rw [he j, Fin.sum_univ_three, b0, b1, b2]

end L18894

open OMA.S_arxiv_2604_18894_c2 L18894 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894_c2.main := by
  have hKL : Feasible AKL := by
    have hd : ∀ i, AKL i i = 1 := by intro i; fin_cases i <;> rfl
    have hl : ∀ i j, j < i → AKL i j = 0 := by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
    refine ⟨hd, hl, ?_⟩
    obtain ⟨b0, b1, b2⟩ := bvec_eq AKL hd hl
    intro s
    fin_cases s
    · refine ⟨!![0, 1, 0; 0, 2, 0; 0, 0, 2], ?_, ?_⟩
      · intro k j; fin_cases k <;> fin_cases j <;> simp
      · intro j; fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_three, b0, b1, b2, act0] <;>
          funext k <;> fin_cases k <;> simp [AKL] <;> norm_num
    · refine ⟨!![2, 0, 0; 1, 0, 1; 0, 0, 2], ?_, ?_⟩
      · intro k j; fin_cases k <;> fin_cases j <;> simp
      · intro j; fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_three, b0, b1, b2, act1] <;>
          funext k <;> fin_cases k <;> simp [AKL] <;> norm_num
    · refine ⟨!![2, 0, 0; 0, 2, 0; 0, 1, 0], ?_, ?_⟩
      · intro k j; fin_cases k <;> fin_cases j <;> simp
      · intro j; fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_three, b0, b1, b2, act2] <;>
          funext k <;> fin_cases k <;> simp [AKL] <;> norm_num
  have hb := bvec_eq AKL hKL.1 hKL.2.1
  have hobjKL : obj AKL = 6 := by
    simp only [obj, Fin.sum_univ_three, hb.1, hb.2.1, hb.2.2, dotProduct, Fin.sum_univ_four]
    simp [AKL]; norm_num
  refine ⟨hKL, hobjKL, ?_⟩
  intro A hA
  obtain ⟨hd, hl, hP⟩ := hA
  obtain ⟨b0, b1, b2⟩ := bvec_eq A hd hl
  obtain ⟨P0, hP0n, hP0e⟩ := hP 0
  obtain ⟨P1, hP1n, hP1e⟩ := hP 1
  obtain ⟨P2, hP2n, hP2e⟩ := hP 2
  have c01 := constr A hd hl 0 P0 hP0e 1
  have c02 := constr A hd hl 0 P0 hP0e 2
  have c11 := constr A hd hl 1 P1 hP1e 1
  have c12 := constr A hd hl 1 P1 hP1e 2
  have c21 := constr A hd hl 2 P2 hP2e 1
  have c22 := constr A hd hl 2 P2 hP2e 2
  simp only [b1, b2, act0, act1, act2] at c01 c02 c11 c12 c21 c22
  simp at c01 c02 c11 c12 c21 c22
  set x := A 0 1 with hx
  set y := A 1 2 with hy
  set z := A 0 2 with hz
  have ha : 0 ≤ -1 - 2 * x := by have := hP0n 0 1; rw [c01.2.2] at this; linarith
  have hb' : 0 ≤ -1 - y - 2 * z := by have := hP0n 0 2; rw [c02.2.2] at this; linarith
  have hc : 0 ≤ 1 + x := by have := hP1n 1 1; rw [c11.2.1] at this; linarith
  have hdd : 0 ≤ z - y := by have := hP1n 1 2; rw [c12.2.1] at this; linarith
  have hf : 0 ≤ 1 - y := by have := hP2n 1 1; rw [c21.2.1] at this; linarith
  have hg : 0 ≤ x + x * y - z := by have := hP2n 0 1; rw [c21.2.2] at this; linarith
  have hh : 0 ≤ 1 + y := by have := hP2n 2 2; rw [c22.1] at this; linarith
  have hi : 0 ≤ (1 - y) * (z - x - x * y) := by
    have := hP2n 0 2; rw [c22.2.2] at this
    have e : (1 - y) * (z - x - x * y) = z * (1 - y) - x * (1 + y) * (1 - y) := by ring
    linarith
  clear c01 c02 c11 c12 c21 c22 hP0e hP1e hP2e hP0n hP1n hP2n hP
  have hy1 : y < 1 := by
    by_contra h
    have h1 : y = 1 := by linarith
    rw [h1] at hb' hdd
    linarith
  have hzx : z = x * (1 + y) := by
    have h1 : 0 < 1 - y := by linarith
    have : 0 ≤ z - x - x * y := (mul_nonneg_iff_of_pos_left h1).mp hi
    linarith
  have hobj : obj A = 2 + ((1 + x) ^ 2 + x ^ 2 + 1) + ((1 + y + z) ^ 2 + z ^ 2 + y ^ 2 + 1) := by
    simp only [obj, Fin.sum_univ_three, b0, b1, b2, dotProduct, Fin.sum_univ_four]
    simp; ring
  have key : obj A = 6 + 2 * ((1 + x) * ((1 + x) - 1)) +
      2 * ((1 + y) * ((1 + y) * ((1 + x) ^ 2 - (1 + x) + 1) - 1)) := by
    rw [hobj, hzx]; ring
  have t1 : (1 + x) * ((1 + x) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
  have h2 : (1 + y) * (2 - (1 + x)) ≤ 1 := by
    have e : (1 + y) * (2 - (1 + x)) = 1 - (x * (1 + y) - y) := by ring
    rw [hzx] at hdd; linarith
  have t2 : (1 + y) * ((1 + x) ^ 2 - (1 + x) + 1) ≤ 1 := by
    have h3 : 0 ≤ (1 + y) * (1 - (1 + x) ^ 2) := by
      have e : 1 - (1 + x) ^ 2 = (-x) * (2 + x) := by ring
      rw [e]; exact mul_nonneg hh (mul_nonneg (by linarith) (by linarith))
    have e : (1 + y) * ((1 + x) ^ 2 - (1 + x) + 1) =
        (1 + y) * (2 - (1 + x)) - (1 + y) * (1 - (1 + x) ^ 2) := by ring
    linarith
  have t3 : (1 + y) * ((1 + y) * ((1 + x) ^ 2 - (1 + x) + 1) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh (by linarith)
  refine ⟨by rw [key, hobjKL]; linarith, ?_⟩
  intro heq
  rw [key, hobjKL] at heq
  have e1 : (1 + x) * ((1 + x) - 1) = 0 := by linarith
  have e3 : (1 + y) * ((1 + y) * ((1 + x) ^ 2 - (1 + x) + 1) - 1) = 0 := by linarith
  have xv : x = -1 := by
    rcases mul_eq_zero.mp e1 with h | h
    · linarith
    · exfalso; linarith
  rw [xv] at e3
  have yv : y = -1 := by
    rw [xv] at h2
    rcases mul_eq_zero.mp e3 with h | h
    · linarith
    · exfalso; norm_num at h h2; linarith
  have zv : z = 0 := by rw [hzx, yv]; ring
  have h10 := hl 1 0 (by decide)
  have h20 := hl 2 0 (by decide)
  have h21 := hl 2 1 (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AKL, hd, h10, h20, h21]
  · exact xv
  · exact zv
  · exact yv
