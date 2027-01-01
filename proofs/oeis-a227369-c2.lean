import OMAStatements.S_oeis_a227369_c2
import Mathlib

namespace OMA.OEISA227369C2

open OMA.S_oeis_a227369_c2

open OMA.S_oeis_a227369_c2

theorem main' : 
    ∀ n : ℕ, newPosition n = leastCode (newSum n)
    := by
  intro n
  have h : firstAt (newPosition n) := by
    unfold newPosition
    by_contra hne
    have h0 : Nat.nth firstAt n ≠ 0 := by
      intro e
      apply hne
      rw [e]
      intro j hj
      omega
    exact hne (Nat.nth_mem n (fun hf => by
      by_contra hlt
      exact h0 (Nat.nth_of_card_le hf (Nat.le_of_not_lt hlt))))
  unfold leastCode newSum
  have hne : {i | partitionSum i = partitionSum (newPosition n)}.Nonempty :=
    ⟨newPosition n, rfl⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    intro i hi
    by_contra hlt
    exact h i (by omega) hi
  · exact Nat.sInf_le (show newPosition n ∈ {i | partitionSum i = partitionSum (newPosition n)}
      from rfl)

end OMA.OEISA227369C2

theorem OMA.solution : type_of% @OMA.S_oeis_a227369_c2.main := by
  exact OMA.OEISA227369C2.main'
