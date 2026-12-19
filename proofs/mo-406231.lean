import OMAStatements.S_mo_406231
import Mathlib

namespace OMA.MO406231

open OMA.S_mo_406231

open OMA.S_mo_406231

theorem main' : 
    ∀ (p : Polynomial ℤ), p ≠ 0 → {x : ℤ | p.IsRoot x}.Finite
    := by
  intro p hp
  refine (p.roots.toFinset.finite_toSet).subset (fun x hx => ?_)
  exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx))

end OMA.MO406231

theorem OMA.solution : type_of% @OMA.S_mo_406231.main := by
  exact OMA.MO406231.main'
