import OMAStatements.S_mo_492844
import Mathlib

namespace OMA.MO492844

open OMA.S_mo_492844

open OMA.S_mo_492844

theorem main' : 
    (∀ (M : Type) (r : M → M → Prop),
        WellFounded r →
        (∀ x y : M, (∀ z : M, r z x ↔ r z y) → x = y) →
        ∀ f : M ≃ M, (∀ x y : M, r (f x) (f y) ↔ r x y) →
        ∀ x : M, f x = x) ∧
    (∃ (M : Type) (r : M → M → Prop),
        (∀ x y : M, (∀ z : M, r z x ↔ r z y) → x = y) ∧
        ¬ WellFounded r ∧
        ∃ (f : M ≃ M), (∀ x y : M, r (f x) (f y) ↔ r x y) ∧ ∃ x : M, f x ≠ x)
    := by
  refine ⟨?_, ?_⟩
  · intro M r hwf hext f hf x
    refine hwf.induction (C := fun y => f y = y) x ?_
    intro x ih
    have ih' : ∀ y : M, r y x → f y = y := ih
    show f x = x
    apply hext
    intro z
    constructor
    · intro hz
      have h1 : r (f.symm z) x :=
        (hf (f.symm z) x).mp (by rw [Equiv.apply_symm_apply]; exact hz)
      have h2 := ih' (f.symm z) h1
      rw [Equiv.apply_symm_apply] at h2
      rw [h2]
      exact h1
    · intro hz
      have h2 := ih' z hz
      have h3 := (hf z x).mpr hz
      rw [h2] at h3
      exact h3
  · refine ⟨ℤ, (· < ·), ?_, ?_, Equiv.addRight (1 : ℤ), ?_, 0, ?_⟩
    · intro x y h
      have h1 : x < x ↔ x < y := h x
      have h2 : y < x ↔ y < y := h y
      omega
    · intro hwf
      obtain ⟨m, _, hm⟩ := hwf.has_min Set.univ ⟨0, Set.mem_univ _⟩
      exact hm (m - 1) (Set.mem_univ _) (show m - 1 < m by omega)
    · intro x y
      show x + 1 < y + 1 ↔ x < y
      omega
    · show (0 : ℤ) + 1 ≠ 0
      omega

end OMA.MO492844

theorem OMA.solution : type_of% @OMA.S_mo_492844.main := by
  exact OMA.MO492844.main'
