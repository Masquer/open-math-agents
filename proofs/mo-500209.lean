import OMAStatements.S_mo_500209
import Mathlib

namespace OMA.MO500209

open OMA.S_mo_500209

open OMA.S_mo_500209

theorem main' : 
    Test 1 1 1 0 ∧
    (∀ p q : ℚ, Test 1 3 p q ∨ Test 2 1 p q ∨ Test 2 3 p q → p = 0 ∧ q = 0) ∧
    (∀ a b m n : ℤ, ∀ D : ℤ → ℤ → ℤ → ℕ,
       (∀ x y z, (D x y z : ℤ) = degree a b m n x y z) →
       0 ≤ 8 * (a*b - m*m - n*n))
    := by
  have NS : ∀ k : ℕ, 1 < k → k < 9 → k ≠ 4 → ¬ IsSquare k := by
    rintro k h1 h2 h3 ⟨c, hc⟩
    have hc2 : c ≤ 2 := by nlinarith
    interval_cases c <;> omega
  have L : ∀ k : ℕ, ¬ IsSquare k → ∀ r q : ℚ, r * r = (k : ℚ) * (q * q) → q = 0 := by
    intro k hk r q h
    by_contra hq
    apply hk
    apply Rat.isSquare_natCast_iff.mp
    have hq2 : q * q ≠ 0 := mul_ne_zero hq hq
    refine ⟨r / q, ?_⟩
    rw [div_mul_div_comm, eq_div_iff hq2]
    exact h.symm
  have N2 := NS 2 (by norm_num) (by norm_num) (by norm_num)
  have N3 := NS 3 (by norm_num) (by norm_num) (by norm_num)
  have N6 := NS 6 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · show ∃ r s : ℚ, r * r = 1 * 1 * (0 * 0) ∧ (1 * s) * (1 * s) = 1 * 1 * (1 * 1)
    exact ⟨0, 1, by norm_num, by norm_num⟩
  · intro p q h
    unfold OMA.S_mo_500209.Test at h
    rcases h with ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩
    · exact ⟨L 3 N3 (3 * s) p (by push_cast; linarith), L 3 N3 r q (by push_cast; linarith)⟩
    · exact ⟨L 2 N2 (1 * s) p (by push_cast; linarith), L 2 N2 r q (by push_cast; linarith)⟩
    · exact ⟨L 6 N6 (3 * s) p (by push_cast; linarith), L 6 N6 r q (by push_cast; linarith)⟩
  · intro a b m n D hD
    have h1 := hD 1 0 0
    have h2 := hD m n a
    have h3 := hD 0 0 1
    have h4 := hD ((b + 1) * m) ((b + 1) * n) 1
    unfold OMA.S_mo_500209.degree at h1 h2 h3 h4
    have p1 := Int.natCast_nonneg (D 1 0 0)
    have p2 := Int.natCast_nonneg (D m n a)
    have p3 := Int.natCast_nonneg (D 0 0 1)
    have p4 := Int.natCast_nonneg (D ((b + 1) * m) ((b + 1) * n) 1)
    have ha : 0 ≤ a := by linarith
    have hb : 0 ≤ b := by linarith
    by_contra hneg
    have hlt : 0 < m * m + n * n - a * b := by linarith
    obtain rfl | hapos := ha.eq_or_lt
    · have hw : 0 ≤ m * m + n * n - 1 := by linarith
      nlinarith [mul_nonneg hb hw]
    · nlinarith [mul_pos hapos hlt]

end OMA.MO500209

theorem OMA.solution : type_of% @OMA.S_mo_500209.main := by
  exact OMA.MO500209.main'
