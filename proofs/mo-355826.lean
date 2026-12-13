import OMAStatements.S_mo_355826
import Mathlib

namespace OMA.MO355826

open OMA.S_mo_355826

open OMA.S_mo_355826

theorem main' : 
    ∀ (n : ℕ)
      (R1 R2 : Fin n → Fin n → Fin n → Fin n → ℂ)
      (Ric : Fin n → Fin n → ℂ)
      (T : Fin n → Fin n → ℂ),
      (∀ k p : Fin n, ∑ j : Fin n, R1 j k p j = Ric p k) →
      (∀ j q : Fin n, ∑ k : Fin n, R2 j k k q = Ric j q) →
      (∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, R1 j k p j * T k p) -
        (∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin n, R2 j k k q * T q j) = 0
    := by
  intro n R1 R2 Ric T h1 h2
  have e1 : ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, R1 j k p j * T k p
      = ∑ k : Fin n, ∑ p : Fin n, Ric p k * T k p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← h1 k p, Finset.sum_mul]
  have e2 : ∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin n, R2 j k k q * T q j
      = ∑ j : Fin n, ∑ q : Fin n, Ric j q * T q j := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← h2 j q, Finset.sum_mul]
  rw [e1, e2, Finset.sum_comm, sub_self]

end OMA.MO355826

theorem OMA.solution : type_of% @OMA.S_mo_355826.main := by
  exact OMA.MO355826.main'
