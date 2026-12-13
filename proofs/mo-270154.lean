import OMAStatements.S_mo_270154
import Mathlib

namespace OMA.MO270154

open OMA.S_mo_270154

open OMA.S_mo_270154

theorem main' : 
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (D S a : H →L[ℂ] H),
      ‖(D + S) * a - a * (D + S)‖ ≤ ‖D * a - a * D‖ + 2 * ‖S‖ * ‖a‖ ∧
      ((∀ x y : H, inner ℂ (D x) y = inner ℂ x (D y)) →
        (∀ x y : H, inner ℂ (S x) y = inner ℂ x (S y)) →
        ∀ (t : ℝ) (x y : H),
          inner ℂ ((D + (t : ℂ) • S) x) y = inner ℂ x ((D + (t : ℂ) • S) y))
    := by
  intro H _ _ D S a
  constructor
  · have e : (D + S) * a - a * (D + S) = (D * a - a * D) + (S * a - a * S) := by
      noncomm_ring
    rw [e]
    have h1 : ‖S * a - a * S‖ ≤ 2 * ‖S‖ * ‖a‖ := by
      have h2 := norm_sub_le (S * a) (a * S)
      have h3 := norm_mul_le S a
      have h4 := norm_mul_le a S
      nlinarith [norm_nonneg S, norm_nonneg a]
    exact (norm_add_le _ _).trans (by linarith)
  · intro hD hS t x y
    have e1 : (D + (t : ℂ) • S) x = D x + (t : ℂ) • S x := rfl
    have e2 : (D + (t : ℂ) • S) y = D y + (t : ℂ) • S y := rfl
    rw [e1, e2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hD, hS]

end OMA.MO270154

theorem OMA.solution : type_of% @OMA.S_mo_270154.main := by
  exact OMA.MO270154.main'
