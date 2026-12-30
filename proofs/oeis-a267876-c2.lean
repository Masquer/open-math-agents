import OMAStatements.S_oeis_a267876_c2
import Mathlib

namespace OMA.OEISA267876C2

open OMA.S_oeis_a267876_c2

open OMA.S_oeis_a267876_c2

open PowerSeries

theorem state_succ (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 233 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

theorem state_zero_ne (j : ℤ) (h : j ≠ 0) : state 0 j = false := by
  show decide (j = 0) = false
  exact decide_eq_false h

theorem far (t : ℕ) (ht : 1 ≤ t) :
    ∀ i : ℤ, (i < -(t : ℤ) ∨ (t : ℤ) < i) → state t i = true := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro i hi
    show eca 233 (state 0 (i - 1)) (state 0 i) (state 0 (i + 1)) = true
    rw [state_zero_ne (i - 1) (by omega), state_zero_ne i (by omega),
      state_zero_ne (i + 1) (by omega)]
    decide
  | succ t _ ih =>
    intro i hi
    rw [state_succ, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

theorem all4 : ∀ i : ℤ, state 4 i = true := by
  intro i
  rcases (by omega : i < -((4 : ℕ) : ℤ) ∨ ((4 : ℕ) : ℤ) < i ∨ (-4 ≤ i ∧ i ≤ 4)) with h | h | h
  · exact far 4 (by norm_num) i (Or.inl h)
  · exact far 4 (by norm_num) i (Or.inr h)
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide +kernel

theorem allon (n : ℕ) (hn : 4 ≤ n) : ∀ i : ℤ, state n i = true := by
  induction n, hn using Nat.le_induction with
  | base => exact all4
  | succ n _ ih =>
    intro i
    rw [state_succ, ih, ih, ih]
    decide

theorem avN : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 10101 ∧ a 3 = 1110111 ∧ a 4 = 111111111 ∧ a 5 = 11111111111 := by
  decide +kernel

theorem av0 : (a 0 : ℤ) = 1 := by
  exact_mod_cast avN.1

theorem av1 : (a 1 : ℤ) = 0 := by
  exact_mod_cast avN.2.1

theorem av2 : (a 2 : ℤ) = 10101 := by
  exact_mod_cast avN.2.2.1

theorem av3 : (a 3 : ℤ) = 1110111 := by
  exact_mod_cast avN.2.2.2.1

theorem av4 : (a 4 : ℤ) = 111111111 := by
  exact_mod_cast avN.2.2.2.2.1

theorem av5 : (a 5 : ℤ) = 11111111111 := by
  exact_mod_cast avN.2.2.2.2.2

theorem a_closed (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) * 9 = 10 ^ (2 * n + 1) - 1 := by
  have h : a n = ∑ k ∈ Finset.range (2 * n + 1), 10 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 10 ^ k) (2 * n + 1)]
    unfold a
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [allon n hn, if_pos rfl]
    simp only [Nat.add_sub_cancel]
  have g := geom_sum_mul (10 : ℤ) (2 * n + 1)
  rw [h]
  push_cast
  linarith

theorem rec_main (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0 := a_closed m (by omega)
  have h1 := a_closed (m + 1) (by omega)
  have h2 := a_closed (m + 2) (by omega)
  have e1 : (10 : ℤ) ^ (2 * (m + 1) + 1) = 100 * 10 ^ (2 * m + 1) := by ring
  have e2 : (10 : ℤ) ^ (2 * (m + 2) + 1) = 10000 * 10 ^ (2 * m + 1) := by ring
  rw [e1] at h1
  rw [e2] at h2
  have s1 : m + 2 - 1 = m + 1 := by omega
  have s2 : m + 2 - 2 = m := by omega
  rw [s1, s2]
  linarith

def CF (n : ℕ) : Prop :=
    (a n : ℤ) - 101 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0) +
        100 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0)
      = (if n = 0 then 1 else 0) - 101 * (if n = 1 then 1 else 0) + 10201 * (if n = 2 then 1 else 0) + 89910 * (if n = 3 then 1 else 0) - 100000 * (if n = 5 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 100 * X)) =
      (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ) := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 100 * X))
      = PowerSeries.mk (fun n => (a n : ℤ)) - (101 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1)
        + (100 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : ℤ⟦X⟧)
      = 1 - (101 : ℕ) • X + (10201 : ℕ) • X ^ 2 + (89910 : ℕ) • X ^ 3 - (100000 : ℕ) • X ^ 5 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  have hn := h n
  unfold CF at hn
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith [hn]

theorem cf0 : CF 0 := by
  unfold CF
  norm_num [av0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [av0, av1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [av0, av1, av2]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [av1, av2, av3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [av2, av3, av4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [av3, av4, av5]

theorem cf_ge (n : ℕ) (hn : 6 ≤ n) : CF n := by
  unfold CF
  have h := rec_main n (by omega)
  rw [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 5 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n)
    with h | h | h | h | h | h | h
  · subst h
    exact cf0
  · subst h
    exact cf1
  · subst h
    exact cf2
  · subst h
    exact cf3
  · subst h
    exact cf4
  · subst h
    exact cf5
  · exact cf_ge n h

theorem main' : 
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 100 * X)) =
      (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ)
    := by
  exact ⟨rec_main, gf_lemma cf_all⟩

end OMA.OEISA267876C2

theorem OMA.solution : type_of% @OMA.S_oeis_a267876_c2.main := by
  exact OMA.OEISA267876C2.main'
