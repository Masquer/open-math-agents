import OMAStatements.S_mo_158429
import Mathlib

open OMA.S_mo_158429 CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158429.main) := by
  intro h
  have key : ∀ (G : Type _) [Group G] [Fintype G] [IsCyclic G], Fintype.card G = 1 := by
    intro G _ _ _
    have h3 := congrFun (h G) (SingleObj.star Unit)
    have h4 : ((Fintype.card Unit : ℚ) / (Fintype.card G : ℚ)) * 1 = 1 := h3
    have hG : (Fintype.card G : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := G)).ne'
    rw [Fintype.card_unit, mul_one, div_eq_iff hG] at h4
    have h5 : (Fintype.card G : ℚ) = 1 := by
      rw [one_mul] at h4
      exact_mod_cast h4.symm
    exact_mod_cast h5
  haveI hZ : IsCyclic (Multiplicative (ZMod 2)) := inferInstance
  have h6 := @key (ULift (Multiplicative (ZMod 2))) _ _
    (isCyclic_of_surjective (MulEquiv.ulift.symm : Multiplicative (ZMod 2) ≃* _) (MulEquiv.surjective _))
  simp [ZMod.card] at h6
