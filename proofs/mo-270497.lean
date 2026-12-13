import OMAStatements.S_mo_270497
import Mathlib

namespace OMA.MO270497

open OMA.S_mo_270497

open OMA.S_mo_270497

theorem main' : 
    (∀ (G : Type) [Group G] [Fintype G], Monoid.exponent G ∣ Fintype.card G) ∧
    (∀ (G : Type) [CommGroup G] [Fintype G],
      IsCyclic G ↔ Monoid.exponent G = Fintype.card G)
    := by
  constructor
  · intro G _ _
    exact Group.exponent_dvd_card
  · intro G _ _
    rw [← Nat.card_eq_fintype_card]
    exact IsCyclic.iff_exponent_eq_card

end OMA.MO270497

theorem OMA.solution : type_of% @OMA.S_mo_270497.main := by
  exact OMA.MO270497.main'
