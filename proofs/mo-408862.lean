import OMAStatements.S_mo_408862
import Mathlib

namespace OMA.MO408862

open OMA.S_mo_408862

open OMA.S_mo_408862

theorem main' : 
    ∀ (R : Type) [CommRing R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
      IsNilpotent M → IsNilpotent (Matrix.trace M)
    := by
  intro R _ n M hM
  exact Matrix.isNilpotent_trace_of_isNilpotent hM

end OMA.MO408862

theorem OMA.solution : type_of% @OMA.S_mo_408862.main := by
  exact OMA.MO408862.main'
