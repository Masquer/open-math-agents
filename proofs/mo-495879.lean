import OMAStatements.S_mo_495879
import Mathlib

namespace OMA.MO495879

open OMA.S_mo_495879

open OMA.S_mo_495879

theorem main' : 
    ∀ (p : ℕ) (G X : Type) [Group G] [Finite X] [MulAction G X],
      p.Prime → IsPGroup p G →
      Nat.card X ≡ Nat.card (MulAction.fixedPoints G X) [MOD p]
    := by
  intro p G X _ _ _ hp hG
  have : Fact p.Prime := ⟨hp⟩
  exact hG.card_modEq_card_fixedPoints X

end OMA.MO495879

theorem OMA.solution : type_of% @OMA.S_mo_495879.main := by
  exact OMA.MO495879.main'
