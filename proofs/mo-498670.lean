import OMAStatements.S_mo_498670
import Mathlib

namespace OMA.MO498670

open OMA.S_mo_498670

open OMA.S_mo_498670

theorem main' : 
    ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] (eps : A →ₐ[k] k),
      (∀ x : A, eps x = 0 → IsNilpotent x) →
        IsLocalRing A ∧ ∀ a : A, IsUnit a ↔ eps a ≠ 0
    := by
  intro k A _ _ _ eps hnil
  have hunit : ∀ a : A, eps a ≠ 0 → IsUnit a := by
    intro a ha
    have h1 : eps (a - algebraMap k A (eps a)) = 0 := by
      rw [map_sub, AlgHom.commutes]
      exact sub_self (eps a)
    have h2 : IsNilpotent (a - algebraMap k A (eps a)) := hnil _ h1
    have h3 : IsUnit (algebraMap k A (eps a)) := (IsUnit.mk0 (eps a) ha).map (algebraMap k A)
    have h4 : Commute (a - algebraMap k A (eps a)) (algebraMap k A (eps a)) :=
      (Algebra.commutes (eps a) (a - algebraMap k A (eps a))).symm
    have h5 := h2.isUnit_add_right_of_commute h3 h4
    rwa [sub_add_cancel] at h5
  have hiff : ∀ a : A, IsUnit a ↔ eps a ≠ 0 := by
    intro a
    constructor
    · intro hu
      exact (hu.map eps).ne_zero
    · exact hunit a
  have hnt : Nontrivial A := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    have h := congrArg eps h10
    rw [map_one, map_zero] at h
    exact one_ne_zero h
  refine ⟨?_, hiff⟩
  exact
    { toNontrivial := hnt
      isUnit_or_isUnit_of_add_one := by
        intro a b hab
        by_cases ha : eps a = 0
        · right
          apply hunit
          intro hb
          have h := congrArg eps hab
          rw [map_add, ha, hb, add_zero, map_one] at h
          exact zero_ne_one h
        · exact Or.inl (hunit a ha) }

end OMA.MO498670

theorem OMA.solution : type_of% @OMA.S_mo_498670.main := by
  exact OMA.MO498670.main'
