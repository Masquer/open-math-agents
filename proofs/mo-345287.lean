import OMAStatements.S_mo_345287
import Mathlib

namespace OMA.MO345287

open OMA.S_mo_345287

open OMA.S_mo_345287

theorem main' : ¬ (
    Function.Injective ccMap
   ) := by
  intro h
  have h1 : ccMap (Finsupp.single (1 : ℂˣ) 1) = ccMap (Finsupp.single (-1 : ℂˣ) 1) := by
    simp [ccMap]
  have h2 := h h1
  have h3 := DFunLike.congr_fun h2 (1 : ℂˣ)
  have hne : ¬ ((-1 : ℂˣ) = 1) := by
    intro h4
    have h5 := congrArg Units.val h4
    norm_num at h5
  simp at h3

end OMA.MO345287

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345287.main) := by
  exact OMA.MO345287.main'
