import OMAStatements.S_mo_133135
import Mathlib

namespace OMA.MO133135

open OMA.S_mo_133135

open OMA.S_mo_133135

theorem main' : 
    ∀ (X : Type) (A B C : X → Int) (a b c d t : Int),
    (∀ i j k : Int, ∃ (n : Int) (x : X),
        n*a + A x = i ∧ n*b + B x = j ∧ n*c + C x = k) →
    (∀ x y, A x * B y + A y * B x = 0 ∧ A x * C y + A y * C x = 0) →
    2*a*t = 0 → (a*d + t = 1 ∨ a*d + t = -1) →
    (∀ x, A x = 0) ∧ (a = 1 ∨ a = -1) ∧ (d = 1 ∨ d = -1)
    := by
  intro X A B C a b c d t h1 h2 h3 h4
  have hA : ∀ x, A x = 0 := by
    intro x0
    by_contra hx
    have hB0 : B x0 = 0 := by
      have e := (h2 x0 x0).1
      have e' : A x0 * B x0 = 0 := by linarith
      exact (mul_eq_zero.mp e').resolve_left hx
    have hC0 : C x0 = 0 := by
      have e := (h2 x0 x0).2
      have e' : A x0 * C x0 = 0 := by linarith
      exact (mul_eq_zero.mp e').resolve_left hx
    have hB : ∀ y, B y = 0 := by
      intro y
      have e := (h2 x0 y).1
      rw [hB0, mul_zero, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hx
    have hC : ∀ y, C y = 0 := by
      intro y
      have e := (h2 x0 y).2
      rw [hC0, mul_zero, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hx
    obtain ⟨n, x, -, e2, e3⟩ := h1 0 1 0
    obtain ⟨m, y, -, -, e6⟩ := h1 0 0 1
    rw [hB x, add_zero] at e2
    rw [hC x, add_zero] at e3
    rw [hC y, add_zero] at e6
    have hn : n ≠ 0 := by
      intro hn0
      rw [hn0, zero_mul] at e2
      exact absurd e2 (by norm_num)
    have hc : c = 0 := (mul_eq_zero.mp e3).resolve_left hn
    rw [hc, mul_zero] at e6
    exact absurd e6 (by norm_num)
  have ha : a ≠ 0 := by
    intro h0
    obtain ⟨n, x, e1, -, -⟩ := h1 1 0 0
    rw [h0, mul_zero, zero_add, hA x] at e1
    exact absurd e1 (by norm_num)
  have ht : t = 0 := by
    have e : a * t = 0 := by linarith
    exact (mul_eq_zero.mp e).resolve_left ha
  rw [ht, add_zero] at h4
  refine ⟨hA, ?_, ?_⟩
  · rcases h4 with h | h
    · exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one d h)
    · exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one (-d) (by linarith))
  · rcases h4 with h | h
    · exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one a (by linarith))
    · exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one (-a) (by linarith))

end OMA.MO133135

theorem OMA.solution : type_of% @OMA.S_mo_133135.main := by
  exact OMA.MO133135.main'
