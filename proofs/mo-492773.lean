import OMAStatements.S_mo_492773
import Mathlib

namespace OMA.MO492773

open OMA.S_mo_492773

open OMA.S_mo_492773

theorem main' : 
    ∀ (R : Type) [CommRing R] (n : ℕ) (A : Matrix (Fin 2) (Fin n) R),
      (∀ i j : Fin n, minor2 A i j = -minor2 A j i) ∧
      (∀ (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin n),
        minor2 (g * A) i j = g.det * minor2 A i j) ∧
      (∀ i j k l : Fin n,
        minor2 A i j * minor2 A k l - minor2 A i k * minor2 A j l +
          minor2 A i l * minor2 A j k = 0)
    := by
  intro R _ n A
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [minor2]
    ring
  · intro g i j
    simp only [minor2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · intro i j k l
    simp only [minor2]
    ring

end OMA.MO492773

theorem OMA.solution : type_of% @OMA.S_mo_492773.main := by
  exact OMA.MO492773.main'
