import OMAStatements.S_mo_438325
import Mathlib

namespace OMA.MO438325

open OMA.S_mo_438325

open OMA.S_mo_438325

theorem main' : 
    ∀ (f : SchwartzMap ℝ ℝ), Continuous f
    := by
  intro f
  exact f.continuous

end OMA.MO438325

theorem OMA.solution : type_of% @OMA.S_mo_438325.main := by
  exact OMA.MO438325.main'
