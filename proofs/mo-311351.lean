import OMAStatements.S_mo_311351
import Mathlib

namespace OMA.MO311351

open OMA.S_mo_311351

open OMA.S_mo_311351

theorem main' : 
    ∀ {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      ((Polynomial.X : Polynomial R) ^ p - 1 = (Polynomial.X - 1) ^ p) ∧
      (∀ n : ℕ, (Polynomial.X : Polynomial R) ^ (p ^ n) - 1 = (Polynomial.X - 1) ^ (p ^ n)) ∧
      (∀ [IsDomain R] (n : ℕ) (a : R), a ^ (p ^ n) = 1 → a = 1)
    := by
  intro R _ p hp _
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pow_char, one_pow]
  · intro n
    rw [sub_pow_char_pow, one_pow]
  · intro _ n a ha
    have h : (a - 1) ^ (p ^ n) = 0 := by
      rw [sub_pow_char_pow, ha, one_pow, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero n hp.out.ne_zero)).mp h)

end OMA.MO311351

theorem OMA.solution : type_of% @OMA.S_mo_311351.main := by
  exact OMA.MO311351.main'
