import OMAStatements.S_mo_380877
import Mathlib

namespace OMA.MO380877

open OMA.S_mo_380877

open OMA.S_mo_380877

theorem main' : 
    ∀ (F G : Type) [Field F] [Group G] [Fintype G],
      (Fintype.card G : F) ≠ 0 →
        IsSemisimpleRing (MonoidAlgebra F G)
    := by
  intro F G _ _ _ h
  have : NeZero (Nat.card G : F) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  infer_instance

end OMA.MO380877

theorem OMA.solution : type_of% @OMA.S_mo_380877.main := by
  exact OMA.MO380877.main'
