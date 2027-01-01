import OMAStatements.S_mo_414412_c2
import Mathlib

open Fin.NatCast OMA.S_mo_414412_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_414412_c2.main := by
  intro n
  refine ⟨fun k => ?_, fun c => ?_, fun a b h => ?_, fun k => ?_, fun c hc => ?_, fun e he => ?_⟩
  · funext v; simp [d1, d2]
  · simp only [eps, d1, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight (1 : Fin (n + 1))) c)
  · exact congrFun h 0
  · refine ⟨fun v => if v = 0 then k else 0, ?_⟩
    simp [eps]
  · have hstep : ∀ v : Fin (n + 1), c (v + 1) = c v := by
      intro v
      have := congrFun hc (v + 1)
      simp only [d1, add_sub_cancel_right, Pi.zero_apply] at this
      linarith
    have hnat : ∀ k : ℕ, c (k : Fin (n + 1)) = c 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, hstep, ih]
    refine ⟨c 0, funext fun v => ?_⟩
    rw [← Fin.cast_val_eq_self v, hnat]
    rfl
  · set C : ℕ → ℤ := fun k => -∑ j ∈ Finset.range (k + 1), e (j : Fin (n + 1))
    refine ⟨fun v => C v.val, funext fun v => ?_⟩
    simp only [d1]
    have htot : ∑ j ∈ Finset.range (n + 1), e (j : Fin (n + 1)) = 0 := by
      rw [← he, eps, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => e (j : Fin (n + 1)))]
      simp
    rw [Fin.coe_sub_one]
    split_ifs with hv
    · subst hv
      simp only [C, htot, Fin.val_zero, zero_add, Finset.sum_range_one, Nat.cast_zero]
      ring
    · obtain ⟨k, hk⟩ : ∃ k, v.val = k + 1 := ⟨v.val - 1, by
        have : v.val ≠ 0 := fun h => hv (Fin.ext h)
        omega⟩
      rw [hk, Nat.add_sub_cancel]
      simp only [C]
      rw [Finset.sum_range_succ _ (k + 1)]
      have : ((k + 1 : ℕ) : Fin (n + 1)) = v := by
        rw [← hk]; exact Fin.cast_val_eq_self v
      rw [this]
      ring
