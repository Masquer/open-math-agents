import OMAStatements.S_mo_323762
import Mathlib

namespace OMA.MO323762

open OMA.S_mo_323762

open OMA.S_mo_323762

theorem main' : ¬ (
    ∃ (W : Type) (_ : Ring W) (_ : Nontrivial W) (x d : W)
      (A : ℤ → AddSubgroup W) (_ : GradedRing A) (w : ℤ),
      d * x - x * d = 1 ∧ x ∈ A 0 ∧ d ∈ A w ∧ w ≠ 0
   ) := by
  rintro ⟨W, instR, instN, x, d, A, instG, w, hcomm, hx, hd, hw⟩
  have h3 : d * x ∈ A (w + 0) := SetLike.mul_mem_graded hd hx
  have h4 : x * d ∈ A (0 + w) := SetLike.mul_mem_graded hx hd
  rw [add_zero] at h3
  rw [zero_add] at h4
  have h1 : (1 : W) ∈ A w := by
    rw [← hcomm]
    exact sub_mem h3 h4
  have h0 : (1 : W) ∈ A 0 := SetLike.one_mem_graded A
  have e1 := DirectSum.decompose_of_mem_same A h0
  have e2 := DirectSum.decompose_of_mem_ne A h1 hw
  rw [e1] at e2
  exact one_ne_zero e2

end OMA.MO323762

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323762.main) := by
  exact OMA.MO323762.main'
