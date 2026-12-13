import OMAStatements.S_mo_363595
import Mathlib

namespace OMA.MO363595

open OMA.S_mo_363595

open OMA.S_mo_363595

theorem main' : 
    ∀ (R : Type) [Ring R] (M : ℤ → Type)
      [∀ n : ℤ, AddCommGroup (M n)] [∀ n : ℤ, Module R (M n)]
      (d : ∀ n : ℤ, M n →ₗ[R] M (n + 1)),
      (∀ n : ℤ, LinearMap.ker (d (n + 1)) = LinearMap.range (d n)) ↔
      (∀ n : ℤ,
        (d (n + 1)).comp (d n) = 0 ∧
        Subsingleton
          (LinearMap.ker (d (n + 1)) ⧸
            (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype))
    := by
  intro R _ M _ _ d
  constructor
  · intro h n
    refine ⟨LinearMap.range_le_ker_iff.mp (h n).ge, ?_⟩
    rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
    exact (h n).le
  · intro h n
    obtain ⟨h1, h2⟩ := h n
    rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top] at h2
    exact le_antisymm h2 (LinearMap.range_le_ker_iff.mpr h1)

end OMA.MO363595

theorem OMA.solution : type_of% @OMA.S_mo_363595.main := by
  exact OMA.MO363595.main'
