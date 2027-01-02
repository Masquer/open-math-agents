import OMAStatements.S_oeis_a288933_c2

-- Upstream: lefttosolve statements/oeis-a288933-c2.lean (declaration OMA.S_oeis_a288933_c2.main)
-- Credit: @TataSatyaPratheek
-- word (n+1) = word n ++ 1 ++ word n ++ 1, |word n| = 3*2^n - 2, word n has 2^n zeros. With
-- s = binary digit sum, s(2^n + j) = 1 + s(j) for j < 2^n, so by induction the k-th zero (k < 2^n,
-- from 0) of word n is at 3k - s(k). Hence a(n) = 3n - 1 - s(n-1) and 3 - a(n)/n = (1 + s(n-1))/n,
-- which is > 0, is ≤ 1 as s(m) ≤ m, and tends to 0 as 2^s(m) ≤ m + 1 and log n / n → 0.

namespace OMA.P_oeis_a288933_c2

open OMA.S_oeis_a288933_c2 Filter

def s (m : ℕ) : ℕ := (Nat.digits 2 m).sum

theorem ds (m : ℕ) : s m = m % 2 + s (m / 2) := by
  unfold s
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]

theorem s_zero : s 0 = 0 := by simp [s]

theorem s_le (m : ℕ) : s m ≤ m := Nat.digit_sum_le 2 m

theorem s_top (n : ℕ) : ∀ j, j < 2 ^ n → s (2 ^ n + j) = 1 + s j := by
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    rw [ds, s_zero]
    norm_num [s_zero]
  | succ n ih =>
    intro j hj
    have h1 : (2 ^ (n + 1) + j) % 2 = j % 2 := by rw [pow_succ]; omega
    have h2 : (2 ^ (n + 1) + j) / 2 = 2 ^ n + j / 2 := by rw [pow_succ]; omega
    have h3 : j / 2 < 2 ^ n := by rw [pow_succ] at hj; omega
    rw [ds (2 ^ (n + 1) + j), h1, h2, ih (j / 2) h3, ds j]
    omega

theorem pow2 (m : ℕ) : 2 ^ s m ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [s_zero]
    · have h := ih (m / 2) (by omega)
      rw [ds m, pow_add]
      rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
      · rw [h2, pow_zero, one_mul]; omega
      · rw [h2, pow_one]; omega

/-- Number of zeros. -/
def nz : List Bool → ℕ
  | [] => 0
  | true :: w => nz w
  | false :: w => nz w + 1

theorem nz_append (u v : List Bool) : nz (u ++ v) = nz u + nz v := by
  induction u with
  | nil => simp [nz]
  | cons b u ih => cases b <;> simp [nz, ih] <;> omega

theorem zeroAt_left (u v : List Bool) : ∀ k, k < nz u → zeroAt (u ++ v) k = zeroAt u k := by
  induction u with
  | nil => intro k hk; simp [nz] at hk
  | cons b u ih =>
    intro k hk
    cases b with
    | true =>
      simp only [List.cons_append, zeroAt]
      rw [ih k (by simpa [nz] using hk)]
    | false =>
      cases k with
      | zero => simp [zeroAt]
      | succ k =>
        simp only [List.cons_append, zeroAt]
        rw [ih k (by simp [nz] at hk; omega)]

theorem zeroAt_right (u v : List Bool) :
    ∀ k, nz u ≤ k → zeroAt (u ++ v) k = u.length + zeroAt v (k - nz u) := by
  induction u with
  | nil => intro k _; simp [nz]
  | cons b u ih =>
    intro k hk
    cases b with
    | true =>
      simp only [List.cons_append, zeroAt, nz] at hk ⊢
      rw [ih k hk, List.length_cons]
      omega
    | false =>
      simp only [nz] at hk
      cases k with
      | zero => omega
      | succ k =>
        simp only [List.cons_append, zeroAt, nz]
        rw [ih k (by omega), List.length_cons, show k + 1 - (nz u + 1) = k - nz u by omega]
        omega

theorem word_succ (n : ℕ) : word (n + 1) = word n ++ [true] ++ word n ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc word (n + 1 + 1) = expand (word (n + 1)) := rfl
      _ = expand (word n ++ [true] ++ word n ++ [true]) := by rw [ih]
      _ = expand (word n) ++ [true] ++ expand (word n) ++ [true] := by simp [expand]
      _ = word (n + 1) ++ [true] ++ word (n + 1) ++ [true] := rfl

theorem word_len (n : ℕ) : (word n).length + 2 = 3 * 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word_succ]
    simp only [List.length_append, List.length_singleton]
    rw [pow_succ]
    omega

theorem word_nz (n : ℕ) : nz (word n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word_succ, nz_append, nz_append, nz_append, ih, pow_succ]
    simp [nz]
    omega

theorem zpos (n : ℕ) : ∀ k, k < 2 ^ n → zeroAt (word n) k + s k = 3 * k := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [word, zeroAt, s_zero]
  | succ n ih =>
    intro k hk
    rw [word_succ, List.append_assoc, List.append_assoc]
    by_cases hkn : k < 2 ^ n
    · rw [zeroAt_left _ _ k (by rw [word_nz]; exact hkn), ih k hkn]
    · have hkn' : 2 ^ n ≤ k := by omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn'
      have hj : j < 2 ^ n := by rw [pow_succ] at hk; omega
      rw [zeroAt_right _ _ _ (by rw [word_nz]; exact hkn'), word_nz,
        show 2 ^ n + j - 2 ^ n = j by omega, List.singleton_append]
      simp only [zeroAt]
      rw [zeroAt_left _ _ j (by rw [word_nz]; exact hj), s_top n j hj]
      have h1 := ih j hj
      have h2 := word_len n
      have h3 := s_le j
      omega

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n + 1 + s (n - 1) = 3 * n := by
  have h := zpos n (n - 1) (by have := @Nat.lt_two_pow_self n; omega)
  unfold a
  omega

theorem ratio (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) / n = 3 - (1 + (s (n - 1) : ℝ)) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : (a n : ℝ) + 1 + (s (n - 1) : ℝ) = 3 * (n : ℝ) := by exact_mod_cast a_eq n hn
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hn'.ne']
  linarith

theorem s_log (n : ℕ) (hn : 1 ≤ n) : (s (n - 1) : ℝ) ≤ Real.log n / Real.log 2 := by
  have h2 : ((2 : ℝ)) ^ (s (n - 1)) ≤ n := by
    exact_mod_cast (show 2 ^ s (n - 1) ≤ n by have := pow2 (n - 1); omega)
  have hl := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hl
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  exact hl

end OMA.P_oeis_a288933_c2

open OMA.P_oeis_a288933_c2 OMA.S_oeis_a288933_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a288933_c2.main := by
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · have T1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have T2 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).congr (fun n => by simp)
    have T3 : Tendsto (fun n : ℕ => 1 / (n : ℝ) + 1 / Real.log 2 * (Real.log n / n)) atTop
        (nhds 0) := by
      have := T1.add (T2.const_mul (1 / Real.log 2))
      rwa [mul_zero, add_zero] at this
    have hh : Tendsto (fun n : ℕ => (1 + (s (n - 1) : ℝ)) / n) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T3 ?_ ?_
      · exact Filter.Eventually.of_forall fun n => by positivity
      · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
        have hb := s_log n hn
        calc (1 + (s (n - 1) : ℝ)) / n ≤ (1 + Real.log n / Real.log 2) / n := by gcongr
          _ = 1 / (n : ℝ) + 1 / Real.log 2 * (Real.log n / n) := by ring
    have h3 : Tendsto (fun n : ℕ => 3 - (1 + (s (n - 1) : ℝ)) / n) atTop (nhds 3) := by
      have := (tendsto_const_nhds (x := (3 : ℝ))).sub hh
      rwa [sub_zero] at this
    refine h3.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    exact (ratio n hn).symm
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ratio n hn, sub_sub_cancel]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn']
    have := s_le (n - 1)
    exact_mod_cast (show 1 + s (n - 1) ≤ n by omega)
  · have h := a_eq n hn
    show (a n : ℤ) = 3 * (n : ℤ) - 1 - (s (n - 1) : ℤ)
    omega
