import OMAStatements.S_oeis_a253687_c2
import Mathlib

namespace OMA.OEISA253687C2

open OMA.S_oeis_a253687_c2

open OMA.S_oeis_a253687_c2

theorem dper (m : ℕ) : d (m + 10) = d (m + 6) := by
  unfold d
  split_ifs <;> omega

theorem astep (n : ℕ) : a (n + 1) = a n + b (n + 1) := rfl

theorem bstep (n : ℕ) : b (n + 2) = b (n + 1) + d (n + 2) := rfl

theorem main' : 
    ∀ n : ℕ, 9 < n →
    (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + a (n - 4) - 2 * a (n - 5) + a (n - 6)
    := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have e1 : m + 10 - 1 = m + 9 := by omega
  have e2 : m + 10 - 2 = m + 8 := by omega
  have e4 : m + 10 - 4 = m + 6 := by omega
  have e5 : m + 10 - 5 = m + 5 := by omega
  have e6 : m + 10 - 6 = m + 4 := by omega
  rw [e1, e2, e4, e5, e6]
  have h10 : a (m + 10) = a (m + 9) + b (m + 10) := astep (m + 9)
  have h9 : a (m + 9) = a (m + 8) + b (m + 9) := astep (m + 8)
  have h6 : a (m + 6) = a (m + 5) + b (m + 6) := astep (m + 5)
  have h5 : a (m + 5) = a (m + 4) + b (m + 5) := astep (m + 4)
  have k10 : b (m + 10) = b (m + 9) + d (m + 10) := bstep (m + 8)
  have k6 : b (m + 6) = b (m + 5) + d (m + 6) := bstep (m + 4)
  have hd := dper m
  omega

end OMA.OEISA253687C2

theorem OMA.solution : type_of% @OMA.S_oeis_a253687_c2.main := by
  exact OMA.OEISA253687C2.main'
