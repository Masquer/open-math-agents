import OMAStatements.S_mo_296699
import Mathlib

namespace OMA.MO296699

open OMA.S_mo_296699

open OMA.S_mo_296699

theorem main' : 
    ∀ (p ℓ : ℕ) [Fact ℓ.Prime], p.Prime → p ≠ ℓ → IsUnit (p : ℤ_[ℓ])
    := by
  intro p ℓ hℓ hp hne
  rw [PadicInt.isUnit_iff]
  have hle := PadicInt.norm_le_one (p : ℤ_[ℓ])
  have hnlt : ¬ ‖(p : ℤ_[ℓ])‖ < 1 := by
    intro hlt
    have h1 : ‖((p : ℤ) : ℤ_[ℓ])‖ < 1 := by
      rw [Int.cast_natCast]
      exact hlt
    rw [PadicInt.norm_int_lt_one_iff_dvd] at h1
    have h2 : ℓ ∣ p := Int.natCast_dvd_natCast.mp h1
    exact hne ((Nat.prime_dvd_prime_iff_eq hℓ.out hp).mp h2).symm
  exact le_antisymm hle (not_lt.mp hnlt)

end OMA.MO296699

theorem OMA.solution : type_of% @OMA.S_mo_296699.main := by
  exact OMA.MO296699.main'
