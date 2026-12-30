-- corrects: oeis-a103910
import Mathlib

/-!
# A103910: Triangle T read by rows: inverse of fibonomial triangle (A010048).

Source: https://oeis.org/A103910

The entry records two claims labelled as conjectures:
* (comment) all rows except the first add to zero;
* (formula) `T(n+k, n) = A010048(n+k-1, k)*T(k, 1)`, `n > 1`.

Reading of the source:
* A010048 is the triangle of Fibonomial coefficients (offset 0):
  `A010048(n, k) = F(n)*F(n-1)*...*F(n-k+1) / (F(k)*F(k-1)*...*F(1))` for `0 ≤ k ≤ n`, with `F` the
  Fibonacci numbers (`Nat.fib`); we take it as a rational number (it is an integer).
* A103910 has offset 1: row `n ≥ 1` has the `n` entries `T(n, 1), ..., T(n, n)` (data
  `1; -1, 1; 0, -1, 1; 1, 0, -2, 1; ...`). `T(n, k)` is the entry in row `n - 1`, column `k - 1`
  (0-based) of the inverse of the `n × n` matrix `(A010048(i, j))_{0 ≤ i, j < n}`; outside
  `1 ≤ k ≤ n` we set `T(n, k) = 0`.

What was corrected (issue #293293): the original edition read the formula's last factor as
`T(k, 1)`, and that fails at the first case, `n = 2`, `k = 1`: `T(3, 2) = -1` while
`A010048(2, 1) * T(1, 1) = 1`. In the entry's own 0-based Riordan description (Peter Bala, Jun 30
2026: the triangle is the generalized Riordan array `(1/E(x), x)`, with `T(k, 0)` the first column)
the relation is `T(n+k, n) = A010048(n+k, k) * T(k, 0)`; in the offset-1 indexing of the data this is
`T(n+k, n) = A010048(n+k-1, k) * T(k+1, 1)`, the first-column entry of row `k + 1`. Check:
`T(3, 2) = -1 = A010048(2, 1) * T(2, 1)`. This edition states the formula with `T(k + 1, 1)` for all
`n > 1` and all `k ≥ 0` (the entry gives no lower bound on `k`; `k = 0` is the unit diagonal), and
keeps the row-sum claim unchanged.
-/

namespace OMA.S_oeis_a103910_c2

/-- A010048: the Fibonomial coefficient `F(n)...F(n-k+1)/(F(k)...F(1))`, and `0` for `k > n`. -/
noncomputable def fibonomial (n k : ℕ) : ℚ :=
  if k ≤ n then
    (∏ i ∈ Finset.range k, (Nat.fib (n - i) : ℚ)) / ∏ i ∈ Finset.range k, (Nat.fib (i + 1) : ℚ)
  else 0

/-- The leading `n × n` block of the Fibonomial triangle (0-based indices). -/
noncomputable def fibMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => fibonomial i.val j.val

/-- A103910 (offset 1): `T(n, k)` for `1 ≤ k ≤ n` is entry `(n-1, k-1)` of the inverse of the
leading `n × n` block of the Fibonomial triangle. -/
noncomputable def T (n k : ℕ) : ℚ :=
  if h : 1 ≤ k ∧ k ≤ n then
    (fibMatrix n)⁻¹ ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩
  else 0

/-- Rows `n ≥ 2` sum to zero, and `T(n+k, n) = A010048(n+k-1, k) * T(k+1, 1)` for `n > 1`. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 1 n, T n k = 0) ∧
    (∀ n k : ℕ, 1 < n → T (n + k) n = fibonomial (n + k - 1) k * T (k + 1) 1) := by
  sorry

end OMA.S_oeis_a103910_c2
