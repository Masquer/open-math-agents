import OMAStatements.S_mo_109636
import Mathlib

namespace OMA.MO109636

open OMA.S_mo_109636

open OMA.S_mo_109636

theorem main' : 
    ∀ (f : Ordinal → Ordinal), StrictMono f → ∀ a, a ≤ f a
    := by
  intro f hf a
  exact hf.le_apply

end OMA.MO109636

theorem OMA.solution : type_of% @OMA.S_mo_109636.main := by
  exact OMA.MO109636.main'
