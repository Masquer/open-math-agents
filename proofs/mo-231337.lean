import OMAStatements.S_mo_231337
import Mathlib

namespace OMA.MO231337

open OMA.S_mo_231337

open OMA.S_mo_231337

theorem main' : 
    ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (p : Polynomial F)
    [Fact ((p.map (algebraMap F E)).Splits)],
    Function.Injective (Polynomial.Gal.galActionHom p E)
    := by
  intro F E _ _ _ p _
  exact Polynomial.Gal.galActionHom_injective p E

end OMA.MO231337

theorem OMA.solution : type_of% @OMA.S_mo_231337.main := by
  exact OMA.MO231337.main'
