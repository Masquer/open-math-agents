import OMAStatements.S_mo_244041
import Mathlib

namespace OMA.MO244041

open OMA.S_mo_244041

open OMA.S_mo_244041

open OMA.S_mo_244041
theorem main' : 
    (∀ k : ℤ,
      (∀ i, det2 (ray k i) (ray k (i+1)) = 1) ∧
      (∀ x y : ℝ, ∃ (i : Fin 4) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧
        x = u * (ray k i).1 + v * (ray k (i+1)).1 ∧
        y = u * (ray k i).2 + v * (ray k (i+1)).2) ∧
      weakData k = ({(0,0)},1) ∧
      (∀ J, intersects k J ↔ J = ![1,-k,1,0]) ∧
      (∀ J, intersects k J → 0 < k →
        ∀ (n : ℕ) (m : Fin n → ℕ), J 1 ≠ (∑ i, (m i : ℤ)))) ∧
    (¬ ∃ rule : (Set L × ℤ) → ℤ,
      ∀ (k : ℤ), 0 < k → ∀ J, intersects k J → rule (weakData k) = J 1)
    := by
  have hD : ∀ (k : ℤ) (J : Fin 4 → ℤ), intersects k J ↔ J = ![1, -k, 1, 0] := by
    intro k J
    constructor
    · rintro ⟨h0, h2, h3, hm⟩
      have h := hm (0, 1)
      rw [Fin.sum_univ_four] at h
      have h' : (0 * 1 + 1 * 0) * J 0 + (0 * 0 + 1 * 1) * J 1 + (0 * (-1) + 1 * k) * J 2 + (0 * 0 + 1 * (-1)) * J 3 = 0 := h
      rw [h0, h2, h3] at h'
      have h1 : J 1 = -k := by omega
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · rintro rfl
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro m
      rw [Fin.sum_univ_four]
      show (m.1 * 1 + m.2 * 0) * 1 + (m.1 * 0 + m.2 * 1) * (-k) + (m.1 * (-1) + m.2 * k) * 1 + (m.1 * 0 + m.2 * (-1)) * 0 = 0
      ring
  have hW : ∀ k : ℤ, weakData k = ({(0, 0)}, 1) := by
    intro k
    show ({m : ℤ × ℤ | ∀ i : Fin 4, i ≠ 1 → pair m (ray k i) = 0}, (1 : ℤ)) = ({(0, 0)}, 1)
    congr 1
    ext m
    constructor
    · intro h
      have h0 : m.1 * 1 + m.2 * 0 = 0 := h 0 (by decide)
      have h3 : m.1 * 0 + m.2 * (-1) = 0 := h 3 (by decide)
      exact Prod.ext (show m.1 = 0 by omega) (show m.2 = 0 by omega)
    · rintro rfl i _
      show (0 : ℤ) * (ray k i).1 + 0 * (ray k i).2 = 0
      ring
  refine ⟨fun k => ⟨?_, ?_, hW k, hD k, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · show (1 : ℤ) * 1 - 0 * 0 = 1
      ring
    · show (0 : ℤ) * k - 1 * (-1) = 1
      ring
    · show (-1 : ℤ) * (-1) - k * 0 = 1
      ring
    · show (0 : ℤ) * 0 - (-1) * 1 = 1
      ring
  · intro x y
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · refine ⟨0, x, y, hx, hy, ?_, ?_⟩
        · show x = x * ((1 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ)
          push_cast
          ring
        · show y = x * ((0 : ℤ) : ℝ) + y * ((1 : ℤ) : ℝ)
          push_cast
          ring
      · refine ⟨3, -y, x, by linarith, hx, ?_, ?_⟩
        · show x = -y * ((0 : ℤ) : ℝ) + x * ((1 : ℤ) : ℝ)
          push_cast
          ring
        · show y = -y * ((-1 : ℤ) : ℝ) + x * ((0 : ℤ) : ℝ)
          push_cast
          ring
    · by_cases hs : 0 ≤ y + (k : ℝ) * x
      · refine ⟨1, y + (k : ℝ) * x, -x, hs, by linarith, ?_, ?_⟩
        · show x = (y + (k : ℝ) * x) * ((0 : ℤ) : ℝ) + -x * ((-1 : ℤ) : ℝ)
          push_cast
          ring
        · show y = (y + (k : ℝ) * x) * ((1 : ℤ) : ℝ) + -x * ((k : ℤ) : ℝ)
          push_cast
          ring
      · refine ⟨2, -x, -(y + (k : ℝ) * x), by linarith, by linarith, ?_, ?_⟩
        · show x = -x * ((-1 : ℤ) : ℝ) + -(y + (k : ℝ) * x) * ((0 : ℤ) : ℝ)
          push_cast
          ring
        · show y = -x * ((k : ℤ) : ℝ) + -(y + (k : ℝ) * x) * ((-1 : ℤ) : ℝ)
          push_cast
          ring
  · intro J hJ hk n m hEq
    have h1 : J 1 = -k := congrFun ((hD k J).mp hJ) 1
    have hs : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := by positivity
    omega
  · rintro ⟨rule, hr⟩
    have e1 := hr 1 (by norm_num) _ ((hD 1 _).mpr rfl)
    have e2 := hr 2 (by norm_num) _ ((hD 2 _).mpr rfl)
    rw [hW] at e1 e2
    exact absurd (e1.symm.trans e2) (by decide)

end OMA.MO244041

theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  exact OMA.MO244041.main'
