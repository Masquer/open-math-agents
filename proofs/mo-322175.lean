import OMAStatements.S_mo_322175
import Mathlib

namespace OMA.MO322175

open OMA.S_mo_322175

open OMA.S_mo_322175

theorem main' : 
    ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime]
      (P : Sylow p G) (Q : Subgroup G),
      IsPGroup p Q → Q ≤ Subgroup.normalizer (P.toSubgroup : Set G) → Q ≤ P.toSubgroup
    := by
  intro G _ _ p _ P Q hQ hle
  have h := hQ.inf_normalizer_sylow P
  calc Q ≤ Q ⊓ Subgroup.normalizer (P.toSubgroup : Set G) := le_inf le_rfl hle
    _ = Q ⊓ P.toSubgroup := h
    _ ≤ P.toSubgroup := inf_le_right

end OMA.MO322175

theorem OMA.solution : type_of% @OMA.S_mo_322175.main := by
  exact OMA.MO322175.main'
