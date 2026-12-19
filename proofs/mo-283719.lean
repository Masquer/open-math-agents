import OMAStatements.S_mo_283719
import Mathlib

namespace OMA.MO283719

open OMA.S_mo_283719

open OMA.S_mo_283719

theorem main' : 
    ∀ (A B : Type) [Field A] [Ring B] [IsDomain B] [Algebra A B] (x : B),
    IsIntegral A x → Irreducible (minpoly A x)
    := by
  intro A B _ _ _ _ x hx
  exact minpoly.irreducible hx

end OMA.MO283719

theorem OMA.solution : type_of% @OMA.S_mo_283719.main := by
  exact OMA.MO283719.main'
