import OMAStatements.S_mo_492167
import Mathlib

namespace OMA.MO492167

open OMA.S_mo_492167

open OMA.S_mo_492167

theorem main' : 
    ∀ (A : Type) [Ring A] (x y z : A),
      comm x x = 0 ∧
      comm x y = -comm y x ∧
      comm (x + y) z = comm x z + comm y z ∧
      comm x (y + z) = comm x y + comm x z ∧
      comm x (comm y z) + comm y (comm z x) + comm z (comm x y) = 0 ∧
      comm x (y * z) = comm x y * z + y * comm x z
    := by
  intro A _ x y z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [OMA.S_mo_492167.comm] <;> noncomm_ring

end OMA.MO492167

theorem OMA.solution : type_of% @OMA.S_mo_492167.main := by
  exact OMA.MO492167.main'
