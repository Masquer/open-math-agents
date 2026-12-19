import OMAStatements.S_mo_134483
import Mathlib

namespace OMA.MO134483

open OMA.S_mo_134483

open OMA.S_mo_134483

theorem main' : 
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) (v : V),
    n ≠ 0 → n • v = 0 → v = 0
    := by
  intro V _ _ n v hn h
  have h1 : ((n : ℚ) • v) = 0 := by
    rw [Nat.cast_smul_eq_nsmul ℚ n v]
    exact h
  exact (smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn)

end OMA.MO134483

theorem OMA.solution : type_of% @OMA.S_mo_134483.main := by
  exact OMA.MO134483.main'
