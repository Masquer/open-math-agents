import OMAStatements.S_mo_384527
import Mathlib

namespace OMA.MO384527

open OMA.S_mo_384527

open OMA.S_mo_384527

theorem main' : 
    ∀ {m n : ℕ} (P : Fin n → MvPolynomial (Fin m) ℚ),
      {z : Fin m → ℚ | ∀ i, MvPolynomial.eval z (P i) = 0} =
      {z : Fin m → ℚ | MvPolynomial.eval z (∑ i, (P i) ^ 2) = 0}
    := by
  intro m n P
  ext z
  have e : MvPolynomial.eval z (∑ i, (P i) ^ 2) = ∑ i, (MvPolynomial.eval z (P i)) ^ 2 := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_pow _ _ _)
  constructor
  · intro h
    show MvPolynomial.eval z (∑ i, (P i) ^ 2) = 0
    rw [e]
    exact Finset.sum_eq_zero (fun i _ => by rw [h i]; ring)
  · intro h i
    have h' : MvPolynomial.eval z (∑ i, (P i) ^ 2) = 0 := h
    rw [e] at h'
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h' i (Finset.mem_univ i)
    exact (pow_eq_zero_iff two_ne_zero).mp h2

end OMA.MO384527

theorem OMA.solution : type_of% @OMA.S_mo_384527.main := by
  exact OMA.MO384527.main'
