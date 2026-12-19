import OMAStatements.S_mo_501508
import Mathlib

namespace OMA.MO501508

open OMA.S_mo_501508

open OMA.S_mo_501508

open OMA.S_mo_501508
theorem main' : 
    (∀ p : ℚ × ℚ × ℚ, plus p = 0 → p = 0) ∧
    (∃ p : ℚ × ℚ × ℚ, p ≠ 0 ∧ minus p = 0) ∧
    ∃ u : ℕ → ℤ, u 0 = 2 ∧ ∀ n : ℕ,
      (5 : ℤ)^(n+1) ∣ u (n+1) - u n ∧
      ∀ (A : Type) [CommRing A], (5 : A)^(n+1) = 0 →
        let a : A := (u n : A)
        ∀ p : A × A × A,
          scaleZ (-a) (scaleZ a p) = p ∧ scaleZ a (scaleZ (-a) p) = p ∧
          minus (scaleZ a p) = plus p ∧ plus (scaleZ (-a) p) = minus p
    := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ h
    have h1 : a ^ 2 + b ^ 2 + c ^ 2 = 0 := h
    have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith [sq_nonneg b, sq_nonneg c]) (sq_nonneg a))
    have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith [sq_nonneg a, sq_nonneg c]) (sq_nonneg b))
    have hc : c = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith [sq_nonneg a, sq_nonneg b]) (sq_nonneg c))
    rw [ha, hb, hc]
    rfl
  · refine ⟨(1, 0, 1), ?_, ?_⟩
    · intro h
      have h1 := congrArg Prod.fst h
      norm_num at h1
    · show (1 : ℚ) ^ 2 + 0 ^ 2 - 1 ^ 2 = 0
      norm_num
  · refine ⟨fun n => 2 ^ 5 ^ n, by norm_num, ?_⟩
    intro n
    have hsq : (5 : ℤ) ^ (n + 1) ∣ (2 ^ 5 ^ n) ^ 2 + 1 := by
      have h0 : (5 : ℤ) ^ (n + 1) ∣ 4 ^ 5 ^ n - (-1) ^ 5 ^ n := by
        have h := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := 5) (a := 4) (b := -1) (by norm_num) n
        exact_mod_cast h
      have hodd : Odd (5 ^ n) := Odd.pow ⟨2, rfl⟩
      rw [hodd.neg_one_pow] at h0
      have e : ((2 : ℤ) ^ 5 ^ n) ^ 2 + 1 = 4 ^ 5 ^ n - -1 := by
        rw [sub_neg_eq_add, ← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e]
      exact h0
    refine ⟨?_, ?_⟩
    · have h0 : (5 : ℤ) ^ (n + 1) ∣ 16 ^ 5 ^ n - 1 ^ 5 ^ n := by
        have h := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := 5) (a := 16) (b := 1) (by norm_num) n
        exact_mod_cast h
      rw [one_pow] at h0
      have e16 : (16 : ℤ) ^ 5 ^ n = (2 ^ 5 ^ n) ^ 4 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have e : (2 : ℤ) ^ 5 ^ (n + 1) - 2 ^ 5 ^ n = 2 ^ 5 ^ n * (16 ^ 5 ^ n - 1) := by
        rw [pow_succ 5 n, pow_mul, e16]
        ring
      show (5 : ℤ) ^ (n + 1) ∣ 2 ^ 5 ^ (n + 1) - 2 ^ 5 ^ n
      rw [e]
      exact Dvd.dvd.mul_left h0 _
    · intro A _ h5 a p
      have ha : a * a = -1 := by
        obtain ⟨c, hc⟩ := hsq
        have h1 := congrArg (Int.cast : ℤ → A) hc
        push_cast at h1
        rw [h5, zero_mul] at h1
        show ((2 ^ 5 ^ n : ℤ) : A) * ((2 ^ 5 ^ n : ℤ) : A) = -1
        push_cast
        linear_combination h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Prod.ext rfl (Prod.ext rfl (show (-a) * (a * p.2.2) = p.2.2 by linear_combination (-p.2.2) * ha))
      · exact Prod.ext rfl (Prod.ext rfl (show a * ((-a) * p.2.2) = p.2.2 by linear_combination (-p.2.2) * ha))
      · show p.1 ^ 2 + p.2.1 ^ 2 - (a * p.2.2) ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
        linear_combination (-(p.2.2 ^ 2)) * ha
      · show p.1 ^ 2 + p.2.1 ^ 2 + ((-a) * p.2.2) ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 - p.2.2 ^ 2
        linear_combination (p.2.2 ^ 2) * ha

end OMA.MO501508

theorem OMA.solution : type_of% @OMA.S_mo_501508.main := by
  exact OMA.MO501508.main'
