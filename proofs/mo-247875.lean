import OMAStatements.S_mo_247875
import Mathlib

namespace OMA.MO247875

open OMA.S_mo_247875

open OMA.S_mo_247875

theorem main' : 
    ((∃ a : A, a ≠ 0 ∧ a.1 = 0) ∧
      ∀ a : A, a.1 = 0 → ∃ b : A, b ≠ 0 ∧ times a b = 0) ∧
    (∀ i j : ℕ, structureCoeff (i+1) (j+1) * s (i+1+(j+1)) =
      s (i+1) * structureCoeff i (j+1) +
      (if (i+1)%2 = 0 then 1 else -1) * s (j+1) * structureCoeff (i+1) j) ∧
    (∀ n a b, diff n (times a b) = times a (diff n b)) ∧
    (∀ n a, diff n (diff (n+1) a) = 0) ∧
    (∀ (n : ℕ) (a : A), (if n = 0 then a.1 = 0 else diff n a = 0) ↔
      ∃ b : A, diff (n+1) b = a) ∧
    (∀ p t, derivation p t ↔ (p = 1 ∨ p = 2 ∨ t = 0)) ∧
    (∀ p t a, evalAt p t p (diff (p+1) a) = 0)
    := by
  have hs : ∀ m : ℕ, m ≠ 0 → OMA.S_mo_247875.s m ≠ 0 := by
    intro m hm
    unfold OMA.S_mo_247875.s
    split_ifs with h
    · exact_mod_cast (by omega : m / 2 ≠ 0)
    · exact one_ne_zero
  have hne : ((0, 1) : OMA.S_mo_247875.A) ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg Prod.snd h)
  refine ⟨⟨⟨(0, 1), hne, rfl⟩, fun a ha => ⟨(0, 1), hne, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · show a.1 * 0 = 0
      exact mul_zero _
    · show a.1 * 1 + a.2 * 0 = 0
      rw [ha]
      ring
  · intro i j
    unfold OMA.S_mo_247875.structureCoeff OMA.S_mo_247875.s
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · have e1 : (i + 1) % 2 = 1 := by omega
      have e2 : (j + 1) % 2 = 1 := by omega
      have e5 : (i + 1 + (j + 1)) % 2 = 0 := by omega
      rw [e1, e2, hi, hj, e5]
      norm_num
    · have e1 : (i + 1) % 2 = 1 := by omega
      have e2 : (j + 1) % 2 = 0 := by omega
      have e5 : (i + 1 + (j + 1)) % 2 = 1 := by omega
      rw [e1, e2, hi, hj, e5]
      norm_num
    · have e1 : (i + 1) % 2 = 0 := by omega
      have e2 : (j + 1) % 2 = 1 := by omega
      have e5 : (i + 1 + (j + 1)) % 2 = 1 := by omega
      rw [e1, e2, hi, hj, e5]
      norm_num
    · have e1 : (i + 1) % 2 = 0 := by omega
      have e2 : (j + 1) % 2 = 0 := by omega
      have e5 : (i + 1 + (j + 1)) % 2 = 0 := by omega
      have e6 : (i + 1 + (j + 1)) / 2 = (i + 1) / 2 + (j + 1) / 2 := by omega
      rw [e1, e2, hi, hj, e5, e6]
      norm_num
  · intro n a b
    refine Prod.ext ?_ ?_
    · show (0 : ℚ) = a.1 * 0
      ring
    · show OMA.S_mo_247875.s n * (a.1 * b.1) = a.1 * (OMA.S_mo_247875.s n * b.1) + a.2 * 0
      ring
  · intro n a
    refine Prod.ext rfl ?_
    show OMA.S_mo_247875.s n * (0 : ℚ) = 0
    exact mul_zero _
  · intro n a
    have key : (∃ b : OMA.S_mo_247875.A, OMA.S_mo_247875.diff (n + 1) b = a) ↔ a.1 = 0 := by
      constructor
      · rintro ⟨b, rfl⟩
        rfl
      · intro h
        have h0 := hs (n + 1) (Nat.succ_ne_zero n)
        refine ⟨(a.2 / OMA.S_mo_247875.s (n + 1), 0), Prod.ext h.symm ?_⟩
        show OMA.S_mo_247875.s (n + 1) * (a.2 / OMA.S_mo_247875.s (n + 1)) = a.2
        field_simp
    rw [key]
    by_cases hn : n = 0
    · rw [if_pos hn]
    · rw [if_neg hn]
      constructor
      · intro h
        have h2 : OMA.S_mo_247875.s n * a.1 = 0 := congrArg Prod.snd h
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 (hs n hn)
        · exact h3
      · intro h
        refine Prod.ext rfl ?_
        show OMA.S_mo_247875.s n * a.1 = 0
        rw [h, mul_zero]
  · intro p t
    constructor
    · intro h
      by_cases h1 : p = 1
      · exact Or.inl h1
      by_cases h2 : p = 2
      · exact Or.inr (Or.inl h2)
      refine Or.inr (Or.inr ?_)
      by_cases h0 : p = 0
      · have h3 := h 0 0
        rw [h0] at h3
        norm_num [OMA.S_mo_247875.structureCoeff] at h3
        linarith
      · have h3 := h 2 (p - 2)
        have e1 : 2 + (p - 2) = p := by omega
        have e2 : ¬ (p - 2 = 0) := by omega
        have e3 : ¬ (2 = p) := by omega
        rw [if_pos e1, if_neg e2, if_neg e3] at h3
        norm_num [OMA.S_mo_247875.structureCoeff] at h3
        linarith
    · rintro (rfl | rfl | rfl) <;> intro i j <;> simp only [OMA.S_mo_247875.structureCoeff] <;> split_ifs <;> first | (exfalso; omega) | ring
  · intro p t a
    show (if p = p then (0 : ℚ) * t else 0) = 0
    rw [if_pos rfl, zero_mul]

end OMA.MO247875

theorem OMA.solution : type_of% @OMA.S_mo_247875.main := by
  exact OMA.MO247875.main'
