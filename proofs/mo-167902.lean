import OMAStatements.S_mo_167902
import Mathlib

namespace OMA.MO167902

open OMA.S_mo_167902

open OMA.S_mo_167902

theorem main' : 
    ∀ (R : Type) [CommRing R] (ι : Type) (p : ι → Ideal R) (x : R),
    x ∈ ⨅ i, p i ↔ ∀ i, x ∈ p i
    := by
  intro R _ ι p x
  exact Submodule.mem_iInf p

end OMA.MO167902

theorem OMA.solution : type_of% @OMA.S_mo_167902.main := by
  exact OMA.MO167902.main'
