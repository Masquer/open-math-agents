import OMAStatements.S_mo_137536
import Mathlib

namespace OMA.MO137536

open OMA.S_mo_137536

open OMA.S_mo_137536

theorem main' : 
    ∀ (G : Type) [CommGroup G] (g : G),
    g ∈ CommGroup.torsion G ↔ IsOfFinOrder g
    := by
  intro G _ g
  exact Iff.rfl

end OMA.MO137536

theorem OMA.solution : type_of% @OMA.S_mo_137536.main := by
  exact OMA.MO137536.main'
