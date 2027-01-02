import OMAReductions.R_oeis_a242247_c2_R1_H1_R1

-- Credit: @vavo

open Real

private theorem nth_lt_of_count (n m : ℕ) (hn : 0 < n) (h : n ≤ Nat.primeCounting' m) :
    Nat.nth Nat.Prime (n-1) < m := by
  by_contra! he
  have := h.trans (Nat.monotone_primeCounting' he)
  rw [Nat.primeCounting'_nth_eq] at this
  omega

private def coeff (n : ℕ) : ℕ :=
  if n < 6 then 4 else if n < 8 then 5 else if n < 16 then 7 else if n < 32 then 8 else 12

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem small_count : ∀ i : Fin 62,
    let n := 4 + 2 * i.val
    n ≤ Nat.primeCounting' (coeff n * n / 2) := by
  decide +kernel

private def exponentBound (n : ℕ) : ℕ :=
  if n < 6 then 6 else if n < 8 then 7 else if n < 16 then 8 else if n < 32 then 10 else 12

private theorem thresholds : ∀ i : Fin 62,
    let n := 4 + 2 * i.val
    let k := exponentBound n
    2^k ≤ (2*n)^2 ∧ 40000 * coeff n ≤ (69*k)^2 := by
  decide +kernel

private theorem lower_log (n k : ℕ) (_hn : 0 < n) (hk : 2^k ≤ (2*n)^2) :
    69 * (k : ℝ) ≤ 200 * log (2 * (n : ℝ)) := by
  have h : (2:ℝ)^k ≤ (2*(n:ℝ))^2 := by exact_mod_cast hk
  have hl := Real.log_le_log (by positivity) h
  rw [log_pow, log_pow] at hl
  norm_num at hl
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
    (show 0 ≤ log 2 - 0.69 by linarith [Real.log_two_gt_d9])]

private theorem low (n : ℕ) (he : n % 2 = 0) (h : 4 ≤ n) (hu : n < 128) :
    2 * (Nat.nth Nat.Prime (n-1) : ℝ) < n * log (2 * (n : ℝ)) ^ 2 := by
  let i : Fin 62 := ⟨(n-4)/2, by omega⟩
  have hi : 4 + 2 * i.val = n := by dsimp [i]; omega
  have hc := small_count i
  have ht := thresholds i
  dsimp only at hc ht
  rw [hi] at hc ht
  have hx := nth_lt_of_count _ _ (by omega) hc
  have hp : 2 * Nat.nth Nat.Prime (n-1) < coeff n * n := by omega
  have hr : 2 * (Nat.nth Nat.Prime (n-1) : ℝ) < (coeff n : ℝ) * n := by exact_mod_cast hp
  have hsq := pow_le_pow_left₀ (by positivity) (lower_log n _ (by omega) ht.1) 2
  have ht' : 40000 * (coeff n : ℝ) ≤ (69 * (exponentBound n : ℝ))^2 := by exact_mod_cast ht.2
  apply hr.trans_le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem estimate (a : ℝ) (ha : 128 ≤ a) (hL : 5 ≤ log (2*a)) :
    let x := a * log (2*a)^2 / 2
    1 < x ∧ a * log x < (x-1) * log 2 - log (x+2) := by
  let L := log (2*a)
  change 5 ≤ L at hL
  let x := a * L^2 / 2
  have ha' : 0 < a := by linarith
  have hl : 0 < L := by linarith
  have hx : 2 ≤ x := by
    dsimp [x]
    nlinarith [mul_le_mul ha (show (25:ℝ) ≤ L^2 by nlinarith) (by norm_num) ha'.le]
  refine ⟨by change 1 < x; linarith, ?_⟩
  change a * log x < (x-1) * log 2 - log (x+2)
  have ht : log x ≤ 2*L - 2 := by
    rw [show x = (2*a)*(L/2)^2 by dsimp [x]; ring,
      log_mul (by positivity) (by positivity), log_pow]
    change L + _ ≤ _
    norm_num
    linarith [log_le_sub_one_of_pos (show 0 < L/2 by positivity)]
  have hu : log (x+2) ≤ 2*L - 1 := by
    have hh := log_le_log (by linarith : 0 < x+2) (show x+2 ≤ 2*x by linarith)
    rw [log_mul (by norm_num) (by linarith)] at hh
    linarith [Real.log_two_lt_d9]
  have hq : L/10 ≤ 0.345 * L^2 - 2*L + 2 := by nlinarith [sq_nonneg (L-5)]
  have hb := mul_le_mul_of_nonneg_left hq ha'.le
  have hc := mul_le_mul_of_nonneg_left (show 0.69 ≤ log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ x-1 by linarith)
  have hd := mul_le_mul_of_nonneg_left ht ha'.le
  have he := mul_le_mul_of_nonneg_right ha hl.le
  have heq : x = a * L^2 / 2 := rfl
  rw [heq] at hc hu hd ⊢
  linarith

theorem OMA.solution : OMA.R_oeis_a242247_c2_R1_H1_R1.H1 := by
  intro n he hn
  by_cases h : n < 128
  · exact low n he hn h
  have hn' : 128 ≤ n := by omega
  have hnR : 128 ≤ (n : ℝ) := by exact_mod_cast hn'
  have hl : 5 ≤ log (2 * (n : ℝ)) := by
    have := lower_log n 16 (by omega) (by norm_num; nlinarith)
    norm_num at this
    linarith
  let x := (n:ℝ) * log (2 * (n:ℝ))^2 / 2
  obtain ⟨hx, hb⟩ := estimate n hnR hl
  have hc : (n:ℝ) < Nat.primeCounting ⌊x⌋₊ :=
    lt_of_lt_of_le ((lt_div_iff₀ (log_pos hx)).mpr hb) (Chebyshev.pi_ge' hx)
  have hc' : n < Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast hc
  have hd : n ≤ Nat.primeCounting' ⌊x⌋₊ := by
    unfold Nat.primeCounting Nat.primeCounting' at hc'
    rw [Nat.count_succ] at hc'
    unfold Nat.primeCounting'
    split at hc' <;> omega
  have hp := nth_lt_of_count _ _ (by omega) hd
  have hp' : (Nat.nth Nat.Prime (n-1) : ℝ) < x :=
    lt_of_lt_of_le (by exact_mod_cast hp) (Nat.floor_le (by dsimp [x]; positivity))
  dsimp [x] at hp'
  linarith
