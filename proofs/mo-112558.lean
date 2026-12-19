import OMAStatements.S_mo_112558
import Mathlib

namespace OMA.MO112558

open OMA.S_mo_112558

open OMA.S_mo_112558

theorem main' : 
    ∀ (ι R S : Type) [Mul R] [Add ι] [SetLike S R] (A : ι → S) [SetLike.GradedMul A]
    (i j : ι) (gi gj : R), gi ∈ A i → gj ∈ A j → gi * gj ∈ A (i + j)
    := by
  intro ι R S _ _ _ A _ i j gi gj hi hj
  exact SetLike.mul_mem_graded hi hj

end OMA.MO112558

theorem OMA.solution : type_of% @OMA.S_mo_112558.main := by
  exact OMA.MO112558.main'
