import OMAStatements.S_mo_344519
import Mathlib

namespace OMA.MO344519

open OMA.S_mo_344519

open OMA.S_mo_344519

theorem main' : 
    ∀ (G : Type) [Group G] [IsSimpleGroup G] (H : Subgroup G), H.Normal →
    H = ⊥ ∨ H = ⊤
    := by
  intro G _ _ H hH
  exact hH.eq_bot_or_eq_top

end OMA.MO344519

theorem OMA.solution : type_of% @OMA.S_mo_344519.main := by
  exact OMA.MO344519.main'
