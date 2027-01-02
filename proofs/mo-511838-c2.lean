import OMAStatements.S_mo_511838_c2
import Mathlib

namespace OMA.MO511838C2

open OMA.S_mo_511838_c2

open OMA.S_mo_511838_c2

theorem mo511_even (n : ℕ) :
    ∑ j ∈ Finset.range n, (if Even j then 1 else 0 : ℕ) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos h]
      obtain ⟨t, rfl⟩ := h
      omega
    · rw [if_neg (Nat.not_even_iff_odd.2 h)]
      obtain ⟨t, rfl⟩ := h
      omega

def mo511_P (k : ℕ) (x : ℚ) : ℚ := ∏ t ∈ Finset.range (k + 1), (x + (t : ℚ))

def mo511_g (k : ℕ) (x : ℚ) (j : ℕ) : ℚ := (-1 : ℚ) ^ j * (k.choose j : ℚ) / (x + (j : ℚ))

def mo511_w (k M j : ℕ) : ℕ := if Even j then (M + j) - k.choose j else k.choose j

theorem mo511_Ppos (k : ℕ) (x : ℚ) (hx : 0 < x) : 0 < mo511_P k x := by
  unfold mo511_P
  exact Finset.prod_pos (fun t _ => add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg t))

theorem mo511_P1 (k : ℕ) (x : ℚ) :
    mo511_P (k + 1) x = mo511_P k x * (x + ((k + 1 : ℕ) : ℚ)) := by
  unfold mo511_P
  exact Finset.prod_range_succ _ _

theorem mo511_P2 (k : ℕ) (x : ℚ) : mo511_P (k + 1) x = mo511_P k (x + 1) * x := by
  unfold mo511_P
  rw [Finset.prod_range_succ']
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    push_cast
    ring
  · simp

theorem mo511_step (k : ℕ) (x : ℚ) (j : ℕ) :
    mo511_g (k + 1) x (j + 1) = mo511_g k x (j + 1) - mo511_g k (x + 1) j := by
  unfold mo511_g
  rw [Nat.choose_succ_succ]
  push_cast
  ring

theorem mo511_A (k : ℕ) : ∀ x : ℚ, 0 < x →
    ∑ j ∈ Finset.range (k + 1), mo511_g k x j = (k.factorial : ℚ) / mo511_P k x := by
  induction k with
  | zero =>
    intro x hx
    simp [mo511_g, mo511_P]
  | succ k ih =>
    intro x hx
    have hx1 : 0 < x + 1 := by linarith
    have T1 := Finset.sum_range_succ' (fun j => mo511_g (k + 1) x j) (k + 1)
    have T3a := Finset.sum_range_succ' (fun j => mo511_g k x j) (k + 1)
    have T3b := Finset.sum_range_succ (fun j => mo511_g k x j) (k + 1)
    have T2 : ∑ j ∈ Finset.range (k + 1), mo511_g (k + 1) x (j + 1) =
        ∑ j ∈ Finset.range (k + 1), mo511_g k x (j + 1) -
          ∑ j ∈ Finset.range (k + 1), mo511_g k (x + 1) j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => mo511_step k x j)
    have hlast : mo511_g k x (k + 1) = 0 := by
      simp [mo511_g, Nat.choose_succ_self]
    have h0 : mo511_g (k + 1) x 0 = mo511_g k x 0 := by
      simp [mo511_g]
    have hsum : ∑ j ∈ Finset.range (k + 1 + 1), mo511_g (k + 1) x j =
        (k.factorial : ℚ) / mo511_P k x - (k.factorial : ℚ) / mo511_P k (x + 1) := by
      rw [← ih x hx, ← ih (x + 1) hx1]
      linarith
    rw [hsum]
    have hy : x + ((k + 1 : ℕ) : ℚ) ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _))
    have hxn : x ≠ 0 := ne_of_gt hx
    rw [← mul_div_mul_right (k.factorial : ℚ) (mo511_P k x) hy,
      ← mul_div_mul_right (k.factorial : ℚ) (mo511_P k (x + 1)) hxn,
      ← mo511_P1, ← mo511_P2, ← sub_div]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

theorem mo511_B (M' : ℕ) : ∀ k : ℕ,
    ((M' + 1 + k : ℕ) : ℚ) * ((M' + k).choose k : ℚ) * (k.factorial : ℚ) =
      mo511_P k ((M' : ℚ) + 1) := by
  intro k
  induction k with
  | zero => simp [mo511_P]
  | succ k ih =>
    have h1 : ((M' + (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
        ((M' : ℚ) + k + 1) * ((M' + k).choose k : ℚ) := by
      have h := Nat.add_one_mul_choose_eq (M' + k) k
      exact_mod_cast h.symm
    rw [mo511_P1, ← ih, Nat.factorial_succ]
    push_cast
    linear_combination ((M' : ℚ) + 1 + (k + 1)) * (k.factorial : ℚ) * h1

theorem mo511_reindex (k m M n : ℕ) (w : ℕ → ℕ)
    (hlo : ∀ j, j ≤ k → 2 ≤ m * (M + j)) (hhi : ∀ j, j ≤ k → m * (M + j) ≤ n) :
    sumOf (fun i => ∑ j ∈ Finset.range (k + 1), if i = m * (M + j) then w j else 0) n
      = ∑ j ∈ Finset.range (k + 1), (w j : ℚ) / ((m * (M + j) : ℕ) : ℚ) := by
  unfold sumOf
  simp only [Nat.cast_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := by
    have h := Finset.mem_range.1 hj
    omega
  rw [Finset.sum_eq_single (m * (M + j))]
  · rw [if_pos rfl]
  · intro i _ hne
    rw [if_neg hne]
    simp
  · intro hnot
    exact absurd (Finset.mem_Icc.2 ⟨hlo j hj', hhi j hj'⟩) hnot

theorem mo511_term (k M' j : ℕ) (hM : 2 ^ k ≤ M' + 1) :
    (mo511_w k (M' + 1) j : ℚ) / (((k / 2 + 1) * (M' + 1 + j) : ℕ) : ℚ) =
      (if Even j then (1 : ℚ) else 0) / ((k / 2 + 1 : ℕ) : ℚ) -
        mo511_g k ((M' : ℚ) + 1) j / ((k / 2 + 1 : ℕ) : ℚ) := by
  have hC : k.choose j ≤ M' + 1 + j := by
    have h := Nat.choose_le_two_pow k j
    omega
  have hMj : ((M' : ℚ) + 1 + (j : ℚ)) ≠ 0 := by positivity
  have hm0 : (((k / 2 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  unfold mo511_g mo511_w
  by_cases he : Even j
  · rw [if_pos he, if_pos he, Nat.cast_sub hC, he.neg_one_pow]
    push_cast
    field_simp
  · rw [if_neg he, if_neg he, (Nat.not_even_iff_odd.1 he).neg_one_pow]
    push_cast
    field_simp
    ring

theorem main' : 
    ∀ k N n : ℕ, 2 ≤ k → Even k → k + 2 ^ k ≤ N → (k / 2 + 1) * N ≤ n →
      ∃ c : ℕ → ℕ,
        sumOf c n = 1 - (1 : ℚ) / (((k / 2 + 1) * N * (N - 1).choose k : ℕ) : ℚ) ∧
        sumOf c n < 1
    := by
  intro k N n hk _ hN hn
  obtain ⟨M', rfl⟩ : ∃ M', N = k + (M' + 1) :=
    ⟨N - k - 1, by have h := Nat.one_le_two_pow (n := k); omega⟩
  have hM : 2 ^ k ≤ M' + 1 := by omega
  have hlo : ∀ j, j ≤ k → 2 ≤ (k / 2 + 1) * (M' + 1 + j) := fun j _ =>
    calc 2 = 2 * 1 := rfl
      _ ≤ (k / 2 + 1) * (M' + 1 + j) := Nat.mul_le_mul (by omega) (by omega)
  have hhi : ∀ j, j ≤ k → (k / 2 + 1) * (M' + 1 + j) ≤ n := fun j hj =>
    le_trans (Nat.mul_le_mul_left _ (by omega)) hn
  have e : k + (M' + 1) - 1 = M' + k := by omega
  have hCpos : (0 : ℚ) < ((M' + k).choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ M' + k)
  have hD : (0 : ℚ) < (((k / 2 + 1) * (k + (M' + 1)) * (k + (M' + 1) - 1).choose k : ℕ) : ℚ) := by
    rw [e]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (Nat.choose_pos (by omega : k ≤ M' + k))
  refine ⟨fun i => ∑ j ∈ Finset.range (k + 1),
    if i = (k / 2 + 1) * (M' + 1 + j) then mo511_w k (M' + 1) j else 0, ?_⟩
  have hval : sumOf (fun i => ∑ j ∈ Finset.range (k + 1),
      if i = (k / 2 + 1) * (M' + 1 + j) then mo511_w k (M' + 1) j else 0) n =
      1 - (1 : ℚ) / (((k / 2 + 1) * (k + (M' + 1)) * (k + (M' + 1) - 1).choose k : ℕ) : ℚ) := by
    rw [mo511_reindex k (k / 2 + 1) (M' + 1) n (mo511_w k (M' + 1)) hlo hhi,
      Finset.sum_congr rfl (fun j _ => mo511_term k M' j hM), Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_div, mo511_A k _ (by positivity), ← mo511_B M' k, e]
    have hE : ∑ j ∈ Finset.range (k + 1), (if Even j then (1 : ℚ) else 0) =
        ((k / 2 + 1 : ℕ) : ℚ) := by
      have h := mo511_even (k + 1)
      have h2 : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
      rw [h2] at h
      rw [← h]
      push_cast
      rfl
    rw [hE]
    have hm0 : (((k / 2 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    have hMk : ((M' : ℚ) + 1 + (k : ℚ)) ≠ 0 := by positivity
    have hkM : ((k : ℚ) + ((M' : ℚ) + 1)) ≠ 0 := by positivity
    have hC0 : ((M' + k).choose k : ℚ) ≠ 0 := ne_of_gt hCpos
    push_cast
    field_simp
    ring
  exact ⟨hval, by rw [hval]; exact sub_lt_self 1 (one_div_pos.2 hD)⟩

end OMA.MO511838C2

theorem OMA.solution : type_of% @OMA.S_mo_511838_c2.main := by
  exact OMA.MO511838C2.main'
