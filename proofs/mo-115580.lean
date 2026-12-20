import OMAStatements.S_mo_115580
import Mathlib

namespace OMA.MO115580

open OMA.S_mo_115580

open OMA.S_mo_115580

theorem main' : 
    Monotone Nat.primeCounting ∧ Monotone Nat.primeCounting'
    := by
  exact ⟨Nat.monotone_primeCounting, Nat.monotone_primeCounting'⟩

end OMA.MO115580

theorem OMA.solution : type_of% @OMA.S_mo_115580.main := by
  exact OMA.MO115580.main'
