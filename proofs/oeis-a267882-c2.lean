import OMAStatements.S_oeis_a267882_c2
import Mathlib

namespace OMA.OEISA267882C2

open OMA.S_oeis_a267882_c2

open OMA.S_oeis_a267882_c2

open PowerSeries

theorem row_succ (t : ℕ) (i : ℤ) :
    row (t + 1) i = rule (row t (i - 1)) (row t i) (row t (i + 1)) := rfl

theorem row_zero_ne (j : ℤ) (h : j ≠ 0) : row 0 j = false := by
  show decide (j = 0) = false
  exact decide_eq_false h

theorem far (t : ℕ) (ht : 1 ≤ t) :
    ∀ i : ℤ, (i < -(t : ℤ) ∨ (t : ℤ) < i) → row t i = true := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro i hi
    show rule (row 0 (i - 1)) (row 0 i) (row 0 (i + 1)) = true
    rw [row_zero_ne (i - 1) (by omega), row_zero_ne i (by omega),
      row_zero_ne (i + 1) (by omega)]
    decide
  | succ t _ ih =>
    intro i hi
    rw [row_succ, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

theorem all4 : ∀ i : ℤ, row 4 i = true := by
  intro i
  rcases (by omega : i < -((4 : ℕ) : ℤ) ∨ ((4 : ℕ) : ℤ) < i ∨ (-4 ≤ i ∧ i ≤ 4)) with h | h | h
  · exact far 4 (by norm_num) i (Or.inl h)
  · exact far 4 (by norm_num) i (Or.inr h)
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide +kernel

theorem allon (n : ℕ) (hn : 4 ≤ n) : ∀ i : ℤ, row n i = true := by
  induction n, hn using Nat.le_induction with
  | base => exact all4
  | succ n _ ih =>
    intro i
    rw [row_succ, ih, ih, ih]
    decide

theorem on_ge (t : ℕ) (ht : 4 ≤ t) : on t = 2 * t + 1 := by
  unfold on
  simp [allon t ht]

theorem a_succ (n : ℕ) : a (n + 1) = a n + on (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

theorem avN : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 10 ∧ a 4 = 19 ∧ a 5 = 30 := by
  decide +kernel

theorem av0 : (a 0 : ℤ) = 1 := by
  exact_mod_cast avN.1

theorem av1 : (a 1 : ℤ) = 1 := by
  exact_mod_cast avN.2.1

theorem av2 : (a 2 : ℤ) = 4 := by
  exact_mod_cast avN.2.2.1

theorem av3 : (a 3 : ℤ) = 10 := by
  exact_mod_cast avN.2.2.2.1

theorem av4 : (a 4 : ℤ) = 19 := by
  exact_mod_cast avN.2.2.2.2.1

theorem av5 : (a 5 : ℤ) = 30 := by
  exact_mod_cast avN.2.2.2.2.2

theorem a_closed (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = (n : ℤ) ^ 2 + 2 * n - 5 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [av3]
    norm_num
  | succ n hn ih =>
    rw [a_succ, on_ge (n + 1) (by omega)]
    push_cast
    rw [ih]
    ring

theorem rec_main (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have s1 : m + 3 - 1 = m + 2 := by omega
  have s2 : m + 3 - 2 = m + 1 := by omega
  have s3 : m + 3 - 3 = m := by omega
  rw [s1, s2, s3, a_closed (m + 3) (by omega), a_closed (m + 2) (by omega),
    a_closed (m + 1) (by omega), a_closed m (by omega)]
  push_cast
  ring

def CF (n : ℕ) : Prop :=
    (a n : ℤ) - 3 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0) +
        3 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0) - (if 3 ≤ n then (a (n - 3) : ℤ) else 0)
      = (if n = 0 then 1 else 0) - 2 * (if n = 1 then 1 else 0) + 4 * (if n = 2 then 1 else 0) -
        (if n = 5 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 1 - 2 * X + 4 * X ^ 2 - X ^ 5 := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 3
      = PowerSeries.mk (fun n => (a n : ℤ))
        - (3 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1)
        + (3 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2)
        - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 3 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : ℤ⟦X⟧)
      = 1 - (2 : ℕ) • X + (4 : ℕ) • X ^ 2 - X ^ 5 := by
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
  norm_num [av0, av1, av2, av3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [av1, av2, av3, av4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [av2, av3, av4, av5]

theorem cf_ge (n : ℕ) (hn : 6 ≤ n) : CF n := by
  unfold CF
  have h := rec_main n (by omega)
  rw [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega),
    if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 5 by omega)]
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

def EC (n : ℕ) : Prop :=
    (a n : ℚ) / (n.factorial : ℚ) =
      (if 2 ≤ n then 1 / ((n - 2).factorial : ℚ) else 0) +
        3 * (if 1 ≤ n then 1 / ((n - 1).factorial : ℚ) else 0) - 5 * (1 / (n.factorial : ℚ)) +
        1 / 2 * (if n = 2 then 1 else 0) + 3 * (if n = 1 then 1 else 0) +
        6 * (if n = 0 then 1 else 0)

theorem egf_lemma (h : ∀ n : ℕ, EC n) :
    PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) =
      PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 := by
  have e : (PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 : ℚ⟦X⟧)
      = PowerSeries.exp ℚ * X ^ 2 + (3 : ℕ) • (PowerSeries.exp ℚ * X ^ 1)
        - (5 : ℕ) • PowerSeries.exp ℚ + (1 / 2 : ℚ) • X ^ 2 + (3 : ℕ) • X
        + (6 : ℕ) • (1 : ℚ⟦X⟧) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_C_mul]
    ring
  rw [e]
  ext n
  have hn := h n
  unfold EC at hn
  simp only [map_add, map_sub, map_nsmul, map_smul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, coeff_exp,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Algebra.algebraMap_self_apply]
  linarith [hn]

theorem ec0 : EC 0 := by
  unfold EC
  have h : (a 0 : ℚ) = 1 := by exact_mod_cast avN.1
  norm_num [h, Nat.factorial]

theorem ec1 : EC 1 := by
  unfold EC
  have h : (a 1 : ℚ) = 1 := by exact_mod_cast avN.2.1
  norm_num [h, Nat.factorial]

theorem ec2 : EC 2 := by
  unfold EC
  have h : (a 2 : ℚ) = 4 := by exact_mod_cast avN.2.2.1
  norm_num [h, Nat.factorial]

theorem ec_ge (n : ℕ) (hn : 3 ≤ n) : EC n := by
  unfold EC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hq : (a (m + 3) : ℚ) = ((m : ℚ) + 3) ^ 2 + 2 * ((m : ℚ) + 3) - 5 := by
    have h3 := a_closed (m + 3) (by omega)
    exact_mod_cast h3
  have f2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have f3 : ((m + 3).factorial : ℚ) =
      ((m : ℚ) + 3) * (((m : ℚ) + 2) * ((m + 1).factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hF : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have s1 : m + 3 - 2 = m + 1 := by omega
  have s2 : m + 3 - 1 = m + 2 := by omega
  rw [if_pos (show 2 ≤ m + 3 by omega), if_pos (show 1 ≤ m + 3 by omega),
    if_neg (show ¬ m + 3 = 2 by omega), if_neg (show ¬ m + 3 = 1 by omega),
    if_neg (show ¬ m + 3 = 0 by omega), s1, s2, hq, f3, f2]
  have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
  have hm3 : (m : ℚ) + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem ec_all (n : ℕ) : EC n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with h | h | h | h
  · subst h
    exact ec0
  · subst h
    exact ec1
  · subst h
    exact ec2
  · exact ec_ge n h

theorem main' : 
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 1 - 2 * X + 4 * X ^ 2 - X ^ 5 ∧
    PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) =
      PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6
    := by
  exact ⟨rec_main, gf_lemma cf_all, egf_lemma ec_all⟩

end OMA.OEISA267882C2

theorem OMA.solution : type_of% @OMA.S_oeis_a267882_c2.main := by
  exact OMA.OEISA267882C2.main'
