import OMAStatements.S_mo_258067
import Mathlib

namespace OMA.MO258067

open OMA.S_mo_258067

open OMA.S_mo_258067

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) (hv : ‖v‖ = 1),
    (stereographic hv).target = Set.univ
    := by
  intro E _ _ v hv
  exact stereographic_target hv

end OMA.MO258067

theorem OMA.solution : type_of% @OMA.S_mo_258067.main := by
  exact OMA.MO258067.main'
