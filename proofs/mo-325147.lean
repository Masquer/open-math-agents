import OMAStatements.S_mo_325147
import Mathlib

namespace OMA.MO325147

open OMA.S_mo_325147

open OMA.S_mo_325147

theorem main' : 
    (∀ (n : ℕ) (c : Fin n → ℕ) (v : Fin n),
      n ≤ ∑ i : Fin n, c i →
      1 ≤ c v ∨ ∃ u : Fin n, u ≠ v ∧ 2 ≤ c u) ∧
    (∀ (n : ℕ) (v : Fin n),
      ∃ c : Fin n → ℕ,
        (∑ i : Fin n, c i) = n - 1 ∧ c v = 0 ∧ ∀ u : Fin n, c u < 2)
    := by
  have hsum : ∀ (n : ℕ) (v : Fin n), ∑ i : Fin n, (if i = v then 0 else 1) = n - 1 := by
    intro n v
    have h2 : ∀ i : Fin n, ((if i = v then 0 else 1) + (if i = v then 1 else 0) : ℕ) = 1 := by
      intro i
      by_cases h : i = v <;> simp [h]
    have h1 : ∑ i : Fin n, ((if i = v then 0 else 1) + (if i = v then 1 else 0)) = n := by
      simp only [h2]
      simp
    rw [Finset.sum_add_distrib] at h1
    have h3 : ∑ i : Fin n, (if i = v then 1 else 0) = 1 := by simp
    omega
  constructor
  · intro n c v hle
    by_contra hcon
    have hv : c v = 0 := by
      by_contra h
      exact hcon (Or.inl (by omega))
    have hu : ∀ u : Fin n, u ≠ v → c u ≤ 1 := by
      intro u hne
      by_contra h
      exact hcon (Or.inr ⟨u, hne, by omega⟩)
    have hle2 : ∑ i : Fin n, c i ≤ ∑ i : Fin n, (if i = v then 0 else 1) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = v
      · simp [h, hv]
      · rw [if_neg h]
        exact hu i h
    have hs := hsum n v
    have hn : 0 < n := Fin.pos v
    omega
  · intro n v
    refine ⟨fun i => if i = v then 0 else 1, hsum n v, ?_, ?_⟩
    · simp
    · intro u
      by_cases h : u = v <;> simp [h]

end OMA.MO325147

theorem OMA.solution : type_of% @OMA.S_mo_325147.main := by
  exact OMA.MO325147.main'
