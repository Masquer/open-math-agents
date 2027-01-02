import OMAStatements.S_oeis_a159619_c2
import Mathlib

namespace OMA.OEISA159619C2

open OMA.S_oeis_a159619_c2

open OMA.S_oeis_a159619_c2

theorem a159_o0 : ones 0 = 0 := by simp [ones]

theorem a159_bitp (m r : ℕ) (hr : r < 2) (h : 0 < 2 * m + r) :
    ones (2 * m + r) = ones m + r := by
  unfold ones
  rw [Nat.digits_def' (by norm_num) h]
  have h1 : (2 * m + r) % 2 = r := by omega
  have h2 : (2 * m + r) / 2 = m := by omega
  rw [h1, h2, List.count_cons]
  interval_cases r <;> simp

theorem a159_bit (m r : ℕ) (hr : r < 2) : ones (2 * m + r) = ones m + r := by
  rcases Nat.eq_zero_or_pos (2 * m + r) with h | h
  · have hm : m = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hm
    subst hr0
    simp
  · exact a159_bitp m r hr h

theorem a159_o1 : ones 1 = 1 := by
  simpa [a159_o0] using a159_bit 0 1 (by norm_num)

theorem a159_o2 : ones 2 = 1 := by
  simpa [a159_o1] using a159_bit 1 0 (by norm_num)

theorem a159_o3 : ones 3 = 2 := by
  simpa [a159_o1] using a159_bit 1 1 (by norm_num)

theorem a159_o4 : ones 4 = 1 := by
  simpa [a159_o2] using a159_bit 2 0 (by norm_num)

theorem a159_top : ∀ k i : ℕ, i < 2 ^ k → ones (2 ^ k + i) = ones i + 1 := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simpa [a159_o0] using a159_o1
  | succ k ih =>
    intro i hi
    have hi' : i / 2 < 2 ^ k := by
      rw [pow_succ] at hi
      omega
    have e1 : 2 ^ (k + 1) + i = 2 * (2 ^ k + i / 2) + i % 2 := by
      rw [pow_succ]
      omega
    have e2 : i = 2 * (i / 2) + i % 2 := by omega
    have e3 : ones i = ones (i / 2) + i % 2 := by
      have h := a159_bit (i / 2) (i % 2) (Nat.mod_lt _ (by norm_num))
      rwa [← e2] at h
    rw [e1, a159_bit _ _ (Nat.mod_lt _ (by norm_num)), ih _ hi', e3]
    omega

theorem a159_len : ∀ k : ℕ, (thueBlock k).length = 2 ^ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (thueBlock k ++ (thueBlock k).map (fun x => 3 - x)).length = 2 ^ (k + 1)
    rw [List.length_append, List.length_map, ih, pow_succ]
    omega

theorem a159_map (f : ℕ → ℕ) (l : List ℕ) (i : ℕ) (h : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h),
    List.getD_eq_getElem _ _ h, List.getElem_map]

theorem a159_get : ∀ k n : ℕ, n < 2 ^ k → (thueBlock k).getD n 0 = 1 + ones n % 2 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [thueBlock, a159_o0]
  | succ k ih =>
    intro n hn
    show (thueBlock k ++ (thueBlock k).map (fun x => 3 - x)).getD n 0 = 1 + ones n % 2
    rcases Nat.lt_or_ge n (2 ^ k) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [a159_len]; exact h)]
      exact ih n h
    · have hn2 : n - 2 ^ k < 2 ^ k := by
        rw [pow_succ] at hn
        omega
      rw [List.getD_append_right _ _ _ _ (by rw [a159_len]; exact h), a159_len,
        a159_map _ _ _ (by rw [a159_len]; exact hn2), ih _ hn2]
      have h2 := a159_top k (n - 2 ^ k) hn2
      have h3 : 2 ^ k + (n - 2 ^ k) = n := by omega
      rw [h3] at h2
      show 3 - (1 + ones (n - 2 ^ k) % 2) = 1 + ones n % 2
      rw [h2]
      omega

theorem a159_tm (n : ℕ) : a001285 n = 1 + ones n % 2 :=
  a159_get n n Nat.lt_two_pow_self

theorem a159_ex (A p : ℕ) (hp : p < 2) : ∃ m : ℕ, A < m ∧ ones m % 2 = p := by
  have h0 := a159_bit (A + 1) 0 (by norm_num)
  have h1 := a159_bit (A + 1) 1 (by norm_num)
  by_cases hq : ones (A + 1) % 2 = p
  · exact ⟨2 * (A + 1) + 0, by omega, by rw [h0]; omega⟩
  · exact ⟨2 * (A + 1) + 1, by omega, by rw [h1]; omega⟩

theorem a159_step (A p : ℕ) (hp : p < 2) :
    sInf {k : ℕ | A + 1 < k ∧ ones (k - 1) % 2 = p} =
      sInf {m : ℕ | A < m ∧ ones m % 2 = p} + 1 := by
  have hS : {m : ℕ | A < m ∧ ones m % 2 = p}.Nonempty := a159_ex A p hp
  obtain ⟨hs1, hs2⟩ := Nat.sInf_mem hS
  have hmin : ∀ x : ℕ, A < x → ones x % 2 = p →
      sInf {m : ℕ | A < m ∧ ones m % 2 = p} ≤ x := fun x h1 h2 => Nat.sInf_le ⟨h1, h2⟩
  generalize sInf {m : ℕ | A < m ∧ ones m % 2 = p} = s at hs1 hs2 hmin ⊢
  have hT : s + 1 ∈ {k : ℕ | A + 1 < k ∧ ones (k - 1) % 2 = p} :=
    ⟨by omega, by rw [Nat.add_sub_cancel]; exact hs2⟩
  have hle := Nat.sInf_le hT
  obtain ⟨ht1, ht2⟩ := Nat.sInf_mem ⟨_, hT⟩
  generalize sInf {k : ℕ | A + 1 < k ∧ ones (k - 1) % 2 = p} = t at hle ht1 ht2 ⊢
  have h5 := hmin (t - 1) (by omega) ht2
  omega

theorem a159_next (n A : ℕ) (h : a026491 n = A + 1) :
    a026491 (n + 1) = sInf {m : ℕ | A < m ∧ ones m % 2 = ones n % 2} + 1 := by
  have e : a026491 (n + 1) =
      sInf {k : ℕ | a026491 n < k ∧ a001285 (k - 1) = a001285 n} := rfl
  rw [e, h, ← a159_step A (ones n % 2) (Nat.mod_lt _ (by norm_num))]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, a159_tm]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

theorem a159_b1 : a026491 1 = 3 + 1 := by
  have h := a159_next 0 0 rfl
  have h3 : (3 : ℕ) ∈ {m : ℕ | 0 < m ∧ ones m % 2 = ones 0 % 2} :=
    ⟨by norm_num, by rw [a159_o3, a159_o0]⟩
  have hle := Nat.sInf_le h3
  obtain ⟨h1, h2⟩ := Nat.sInf_mem ⟨_, h3⟩
  rw [h]
  generalize sInf {m : ℕ | 0 < m ∧ ones m % 2 = ones 0 % 2} = s at hle h1 h2 ⊢
  interval_cases s
  · rw [a159_o1, a159_o0] at h2
    omega
  · rw [a159_o2, a159_o0] at h2
    omega
  · rfl

theorem a159_b2 : a026491 2 = 4 + 1 := by
  have h := a159_next 1 3 a159_b1
  have h4 : (4 : ℕ) ∈ {m : ℕ | 3 < m ∧ ones m % 2 = ones 1 % 2} :=
    ⟨by norm_num, by rw [a159_o4, a159_o1]⟩
  have hle := Nat.sInf_le h4
  obtain ⟨h1, h2⟩ := Nat.sInf_mem ⟨_, h4⟩
  rw [h]
  generalize sInf {m : ℕ | 3 < m ∧ ones m % 2 = ones 1 % 2} = s at hle h1 h2 ⊢
  omega

theorem a159_all : ∀ j : ℕ, a026491 (j + 2) = a (j + 1) + 1 := by
  intro j
  induction j with
  | zero => exact a159_b2
  | succ j ih =>
    have h := a159_next (j + 2) (a (j + 1)) ih
    exact h

theorem main' : 
    ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = (a026491 (1 + n) : ℤ) - 1
    := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := a159_all j
  have e : 1 + (j + 1) = j + 2 := by omega
  rw [e, h]
  push_cast
  ring

end OMA.OEISA159619C2

theorem OMA.solution : type_of% @OMA.S_oeis_a159619_c2.main := by
  exact OMA.OEISA159619C2.main'
