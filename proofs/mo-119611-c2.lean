import OMAStatements.S_mo_119611_c2

open OMA.S_mo_119611_c2
open scoped ArithmeticFunction.sigma

private theorem total (n : ℕ) : σ 1 n = n + aliquot n := by
  simp only [ArithmeticFunction.sigma_apply, pow_one,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, aliquot, Nat.add_comm]

private theorem positive_gap (m : ℕ) (hm : 1 < m) : 0 < aliquot m := by
  have h : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hm
  exact lt_of_lt_of_le Nat.one_pos
    (Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h)

private theorem power_sum (k : ℕ) : σ 1 (2 ^ k) + 1 = 2 ^ k * 2 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
  simp only [mul_one]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_119611_c2.main := by
  constructor
  · intro B n
    rw [generate, Finset.mem_image, total n, Nat.add_sub_cancel_left, total]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨_, h, hb, he⟩ := Finset.mem_filter.mp hm
      exact ⟨by omega, hb, by rw [he]⟩
    · rintro ⟨hn, hb, he⟩
      have hm : 1 < aliquot n := by
        by_contra! h
        interval_cases hv : aliquot n
        · simp [aliquot] at he
          omega
        · simp [aliquot] at he
          subst n
          simp [aliquot] at hv
      have hp := positive_gap _ hm
      refine ⟨aliquot n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hm, by omega, ?_⟩, he⟩
      exact congrArg aliquot he
  · intro k
    have h := power_sum k
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    have e : σ 1 (2 ^ k) - 2 ^ k = 2 ^ k - 1 := by omega
    rw [e, total, ← Nat.sum_properDivisors_eq_one_iff_prime]
    unfold aliquot
    omega
