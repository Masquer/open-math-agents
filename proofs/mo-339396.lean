import OMAStatements.S_mo_339396
import Mathlib

namespace OMA.MO339396

open OMA.S_mo_339396

open OMA.S_mo_339396

theorem main' : 
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ[ℂ] H),
      (∀ x y : H, inner ℂ (T x) y = inner ℂ x (T y)) →
      (∀ x : H, 0 ≤ (inner ℂ x (T x)).re) →
      (∀ x : H, ‖x‖ ≤ ‖T x + x‖) ∧
      Function.Injective (fun x : H => T x + x)
    := by
  intro H _ _ T _ hpos
  have key : ∀ x : H, ‖x‖ ≤ ‖T x + x‖ := by
    intro x
    by_cases hx : ‖x‖ = 0
    · rw [hx]
      exact norm_nonneg _
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have h1 : (inner ℂ x (T x + x)).re = (inner ℂ x (T x)).re + ‖x‖ ^ 2 := by
        rw [inner_add_right, Complex.add_re]
        congr 1
        exact inner_self_eq_norm_sq (𝕜 := ℂ) x
      have h2 : (inner ℂ x (T x + x)).re ≤ ‖x‖ * ‖T x + x‖ := re_inner_le_norm (𝕜 := ℂ) x (T x + x)
      have h3 := hpos x
      have h4 : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖T x + x‖ := by nlinarith
      exact le_of_mul_le_mul_left h4 hxpos
  refine ⟨key, ?_⟩
  intro x y hxy
  have hxy' : T x + x = T y + y := hxy
  have h5 : T (x - y) + (x - y) = 0 := by
    rw [map_sub, sub_add_sub_comm, hxy', sub_self]
  have h6 := key (x - y)
  rw [h5, norm_zero] at h6
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h6)

end OMA.MO339396

theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  exact OMA.MO339396.main'
