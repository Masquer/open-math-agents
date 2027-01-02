import OMAStatements.S_oeis_a103910_c2

-- Upstream: lefttosolve statements/oeis-a103910-c2.lean (declaration OMA.S_oeis_a103910_c2.main)
-- Credit: @TataSatyaPratheek
-- P(m) = F(1)...F(m), so A010048(n, k) = P(n)/(P(k) P(n-k)). Let e(0) = 1 and
-- e(m) = -Σ_{t<m} e(t)/P(m-t), so Σ_{t≤m} e(t)/P(m-t) = [m = 0] (e is the coefficient sequence of
-- 1/E(x), E(x) = Σ x^m/P(m)). Then U(i, j) = P(i) e(i-j)/P(j) (j ≤ i) is a right inverse of the
-- n × n Fibonomial block, so T(n, k) = P(n-1) e(n-k)/P(k-1). Row sums: P(n-1) Σ_s e(n-1-s)/P(s) = 0.
-- Column relation: P(n+k-1) e(k)/P(n-1) = [P(n+k-1)/(P(k) P(n-1))] * P(k) e(k).

namespace OMA.P_oeis_a103910_c2

open OMA.S_oeis_a103910_c2

noncomputable def P (m : ℕ) : ℚ := ∏ i ∈ Finset.range m, (Nat.fib (i + 1) : ℚ)

theorem P_pos (m : ℕ) : 0 < P m :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos i)

theorem P_ne (m : ℕ) : P m ≠ 0 := (P_pos m).ne'

theorem P_zero : P 0 = 1 := by simp [P]

theorem P_succ (m : ℕ) : P (m + 1) = P m * (Nat.fib (m + 1) : ℚ) := by
  simp [P, Finset.prod_range_succ]

theorem top_prod (n : ℕ) :
    ∀ k, k ≤ n → P (n - k) * ∏ i ∈ Finset.range k, (Nat.fib (n - i) : ℚ) = P n := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 : n - k = (n - (k + 1)) + 1 := by omega
    rw [Finset.prod_range_succ, ← ih (by omega), h1, P_succ]
    ring

theorem fibonomial_eq (n k : ℕ) (h : k ≤ n) : fibonomial n k = P n / (P k * P (n - k)) := by
  have h2 := top_prod n k h
  have hk : ∏ i ∈ Finset.range k, (Nat.fib (i + 1) : ℚ) = P k := rfl
  rw [fibonomial, if_pos h, hk, ← h2]
  have := P_ne k
  have := P_ne (n - k)
  field_simp

noncomputable def e : ℕ → ℚ
  | 0 => 1
  | m + 1 => -∑ t : Fin (m + 1), e t / P (m + 1 - t)

theorem e_succ (m : ℕ) : e (m + 1) = -∑ t : Fin (m + 1), e t / P (m + 1 - t) := by
  rw [e]

theorem e_sum (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), e t / P (m - t) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [e, P_zero]
  | succ m =>
    have hF : ∑ t : Fin (m + 1), e t / P (m + 1 - t) =
        ∑ t ∈ Finset.range (m + 1), e t / P (m + 1 - t) :=
      Fin.sum_univ_eq_sum_range (fun t => e t / P (m + 1 - t)) (m + 1)
    rw [Finset.sum_range_succ, Nat.sub_self, P_zero, div_one, if_neg (by omega), e_succ, hF]
    ring

theorem e_sum' (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), e (m - s) / P s = if m = 0 then 1 else 0 := by
  rw [← e_sum m, ← Finset.sum_range_reflect (fun t => e t / P (m - t)) (m + 1)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  show e (m - s) / P s = e (m + 1 - 1 - s) / P (m - (m + 1 - 1 - s))
  rw [show m + 1 - 1 - s = m - s by omega, show m - (m - s) = s by omega]

theorem row_sum (i l : ℕ) :
    ∑ j ∈ Finset.range (i + 1),
      fibonomial i j * (if l ≤ j then P j * e (j - l) / P l else 0) = if i = l then 1 else 0 := by
  by_cases hli : l ≤ i
  · obtain ⟨m, rfl⟩ : ∃ m, i = l + m := ⟨i - l, by omega⟩
    rw [show l + m + 1 = l + (m + 1) by ring, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun x hx => by
        rw [Finset.mem_range] at hx
        rw [if_neg (by omega), mul_zero]), zero_add]
    have hterm : ∀ s ∈ Finset.range (m + 1),
        fibonomial (l + m) (l + s) * (if l ≤ l + s then P (l + s) * e (l + s - l) / P l else 0)
          = P (l + m) / P l * (e s / P (m - s)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [if_pos (by omega), fibonomial_eq _ _ (by omega), show l + s - l = s by omega,
        show l + m - (l + s) = m - s by omega]
      have := P_ne (l + s)
      have := P_ne l
      have := P_ne (m - s)
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, e_sum]
    by_cases hm : m = 0
    · subst hm
      simp [P_ne]
    · rw [if_neg hm, if_neg (by omega), mul_zero]
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    rw [if_neg (by omega), mul_zero]

noncomputable def U (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if j.val ≤ i.val then P i * e (i - j) / P j else 0

theorem mul_U (n : ℕ) : fibMatrix n * U n = 1 := by
  ext i l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : ∑ j : Fin n, fibMatrix n i j * U n j l = ∑ j ∈ Finset.range n,
      fibonomial i j * (if (l : ℕ) ≤ j then P j * e (j - l) / P l else 0) :=
    Fin.sum_univ_eq_sum_range
      (fun j => fibonomial i j * (if (l : ℕ) ≤ j then P j * e (j - l) / P l else 0)) n
  have hsub : Finset.range ((i : ℕ) + 1) ⊆ Finset.range n := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  rw [h1, ← Finset.sum_subset hsub ?_, row_sum]
  · rcases eq_or_ne i l with h | h
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]
  · intro x _ hx
    rw [Finset.mem_range] at hx
    rw [fibonomial, if_neg (by omega), zero_mul]

theorem T_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    T n k = P (n - 1) * e (n - k) / P (k - 1) := by
  have hinv : (fibMatrix n)⁻¹ = U n := Matrix.inv_eq_right_inv (mul_U n)
  unfold T
  rw [dif_pos ⟨hk, hkn⟩, hinv]
  show (if k - 1 ≤ n - 1 then P (n - 1) * e (n - 1 - (k - 1)) / P (k - 1) else 0) = _
  rw [if_pos (by omega), show n - 1 - (k - 1) = n - k by omega]

end OMA.P_oeis_a103910_c2

open OMA.P_oeis_a103910_c2 OMA.S_oeis_a103910_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a103910_c2.main := by
  refine ⟨fun n hn => ?_, fun n k hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : ∀ k ∈ Finset.Icc 1 (m + 1),
        T (m + 1) k = P m * (e (m - (k - 1)) / P (k - 1)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [T_eq _ _ hk.1 hk.2, show m + 1 - 1 = m by omega, show m + 1 - k = m - (k - 1) by omega]
      ring
    have hI : Finset.Icc 1 (m + 1) =
        (Finset.range (m + 1)).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩
        omega
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, hI, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
    rw [e_sum', if_neg (by omega), mul_zero]
  · rw [T_eq (n + k) n (by omega) (by omega), T_eq (k + 1) 1 le_rfl (by omega),
      fibonomial_eq _ _ (by omega), show n + k - n = k by omega, show k + 1 - 1 = k by omega,
      show n + k - 1 - k = n - 1 by omega, Nat.sub_self, P_zero]
    have := P_ne k
    have := P_ne (n - 1)
    field_simp
