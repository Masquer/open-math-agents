import OMAStatements.S_mo_244271
import Mathlib

namespace OMA.MO244271

open OMA.S_mo_244271

open OMA.S_mo_244271

theorem main' : 
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (E : Submodule ℝ B),
      E ≠ ⊤ →
      interior (E : Set B) = ∅ ∧
      (IsClosed (E : Set B) → IsNowhereDense (E : Set B))
    := by
  intro B _ _ E hE
  have h1 : interior (E : Set B) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (fun h => hE (Submodule.eq_top_of_nonempty_interior' E h))
  refine ⟨h1, fun hc => ?_⟩
  unfold IsNowhereDense
  rw [hc.closure_eq]
  exact h1

end OMA.MO244271

theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  exact OMA.MO244271.main'
