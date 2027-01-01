import OMAStatements.S_mo_374371_c2
import Mathlib

namespace OMA.MO374371C2

open OMA.S_mo_374371_c2

open OMA.S_mo_374371_c2

theorem hu (x : Fin 4 → ℝ) :
    (Finset.univ : Finset (Fin 4)).val.map x = (([x 0, x 1, x 2, x 3] : List ℝ) : Multiset ℝ) := by
  have h0 : (Finset.univ : Finset (Fin 4)).val
      = (([(0 : Fin 4), 1, 2, 3] : List (Fin 4)) : Multiset (Fin 4)) := by decide
  rw [h0]
  rfl

theorem es (x : Fin 4 → ℝ) :
    (Finset.univ.val.map x).esymm 1 = x 0 + x 1 + x 2 + x 3 ∧
    (Finset.univ.val.map x).esymm 2
      = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 ∧
    (Finset.univ.val.map x).esymm 3
      = x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 := by
  rw [hu x]
  refine ⟨?_, ?_, ?_⟩
  · simp [Multiset.esymm, Multiset.powersetCard_coe, List.sublistsLen_succ_cons]
    try ring
  · simp [Multiset.esymm, Multiset.powersetCard_coe, List.sublistsLen_succ_cons]
    try ring
  · simp [Multiset.esymm, Multiset.powersetCard_coe, List.sublistsLen_succ_cons]
    try ring

theorem coneIff (x : Fin 4 → ℝ) :
    x ∈ @cone 4 3 ↔ (0 ≤ x 0 + x 1 + x 2 + x 3 ∧
      0 ≤ x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 ∧
      0 ≤ x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3) := by
  obtain ⟨h1, h2, h3⟩ := es x
  constructor
  · intro h
    have h' : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → 0 ≤ (Finset.univ.val.map x).esymm j := h
    have a1 := h' 1 (by norm_num) (by norm_num)
    have a2 := h' 2 (by norm_num) (by norm_num)
    have a3 := h' 3 (by norm_num) (by norm_num)
    rw [h1] at a1
    rw [h2] at a2
    rw [h3] at a3
    exact ⟨a1, a2, a3⟩
  · rintro ⟨a1, a2, a3⟩
    show ∀ j : ℕ, 1 ≤ j → j ≤ 3 → 0 ≤ (Finset.univ.val.map x).esymm j
    intro j hj1 hj3
    interval_cases j
    · rw [h1]
      exact a1
    · rw [h2]
      exact a2
    · rw [h3]
      exact a3

theorem pos12 (x : Fin 4 → ℝ) (a1 : 0 ≤ x 0 + x 1 + x 2 + x 3)
    (a2 : 0 ≤ x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3)
    (a3 : 0 ≤ x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3) :
    0 ≤ x 1 + x 2 := by
  by_contra hneg
  have hn : x 1 + x 2 < 0 := lt_of_not_ge hneg
  have hs : 0 ≤ -(x 1 + x 2) := by linarith
  have hc : 0 ≤ x 0 + x 3 - (x 1 + x 2) := by linarith
  have hq : 0 < (x 1 + x 2) ^ 2 := by nlinarith [mul_pos_of_neg_of_neg hn hn]
  have h3 : 0 < 3 * (x 0 + x 3) + (x 1 + x 2) := by linarith
  nlinarith [mul_nonneg hs a2, mul_nonneg (sq_nonneg (x 1 - x 2)) hc, mul_pos hq h3, a3]

theorem v2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl

theorem v3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

noncomputable def yv (α : ℝ) : Fin 4 → ℝ := ![-2 * α, 1 + 2 * α, 1 + 2 * α, -2 * α]

theorem main' : ¬ (
    ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n →
      ∃ α : ℝ, (∀ x : Fin n → ℝ, x ≠ 0 → 0 < form α x x) ∧
        @cone n k = dual α (cone k)
   ) := by
  intro h
  obtain ⟨α, -, hα⟩ := h 4 (by norm_num) 3 (by norm_num) (by norm_num)
  have m1 : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ @cone 4 3 := by
    rw [coneIff]
    norm_num [v2, v3]
  have m2 : (![-1, 3, 3, 3] : Fin 4 → ℝ) ∈ @cone 4 3 := by
    rw [coneIff]
    norm_num [v2, v3]
  have m1' : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ dual α (@cone 4 3) := by
    rw [← hα]
    exact m1
  have k1 : form α ![-1, 3, 3, 3] ![1, 0, 0, 0] ≥ 0 := m1' _ m2
  have k2 : 1 ≤ 8 * α := by
    norm_num [form, Fin.sum_univ_four, v2, v3] at k1
    linarith
  have m3 : yv α ∈ dual α (@cone 4 3) := by
    show ∀ x ∈ @cone 4 3, form α x (yv α) ≥ 0
    intro x hx
    rw [coneIff] at hx
    obtain ⟨a1, a2, a3⟩ := hx
    have key := pos12 x a1 a2 a3
    have e : form α x (yv α) = (1 + 4 * α) * (x 1 + x 2) := by
      simp [form, Fin.sum_univ_four, yv, v2, v3]
      ring
    rw [e]
    exact mul_nonneg (by linarith) key
  have m4 : yv α ∈ @cone 4 3 := by
    rw [hα]
    exact m3
  rw [coneIff] at m4
  obtain ⟨-, -, b3⟩ := m4
  simp [yv, v2, v3] at b3
  nlinarith [sq_nonneg α]

end OMA.MO374371C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374371_c2.main) := by
  exact OMA.MO374371C2.main'
