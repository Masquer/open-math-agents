import OMAStatements.S_mo_234306
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234306.main) := by
  intro h
  obtain ⟨p, hp, hdeg⟩ := (h 0 1 (by norm_num)).nonempty
  have h2 : ∀ q : Polynomial (ZMod p), q.natDegree ≤ 1 → 4 - (q ^ 2).natDegree ≠ 1 := by
    intro q hq
    have := Polynomial.natDegree_pow_le (p := q) (n := 2)
    omega
  exact h2 _ (by compute_degree) hdeg
