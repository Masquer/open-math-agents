import OMAStatements.S_mo_246977
import Mathlib

namespace OMA.MO246977

open OMA.S_mo_246977

open OMA.S_mo_246977

theorem main' : 
    ∀ (R : Type) [CommSemiring R] (f g : ArithmeticFunction R),
    f.IsMultiplicative → g.IsMultiplicative → (f * g).IsMultiplicative
    := by
  intro R _ f g hf hg
  exact hf.mul hg

end OMA.MO246977

theorem OMA.solution : type_of% @OMA.S_mo_246977.main := by
  exact OMA.MO246977.main'
