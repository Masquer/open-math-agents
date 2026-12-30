-- corrects: oeis-a347840
import Mathlib

/-!
# OEIS A347840: A surjective map of the positive numbers congruent to 5 modulo 8 (A004770)
to the positive numbers congruent to 1, 3, or 7 modulo 8 (A047529).

Source: https://oeis.org/A347840 (Wolfdieter Lang)

The entry maps `b(n) = A004770(n) = 8n - 3` to `a(n)`; its PARI program (Ruud H.G. van Tol) starts
from `2n - 1` and divides by 4 while the value is `5 (mod 8)`. With `2n - 1 ≡ 5 (mod 8)` exactly when
`n ≡ 3 (mod 4)`, and `(2n - 1) >> 2 = 2 * ((n + 1) / 4) - 1` then, this is the recursion `aAux`
below (unchanged from the original edition).

The entry's claims:
* (name) the map is a surjection onto A047529: every `a(n)` is congruent to 1, 3 or 7 modulo 8,
  and every positive number congruent to 1, 3 or 7 modulo 8 is some `a(n)`;
* (formula) `a(n) = (2*A065883((3*b(n)+1)/2) - 1)/3` with `b(n) = A004770(n)`, where A065883(m)
  removes all factors 4 from `m`.

What was corrected (issue #197032): the original edition stated `a(n) < 2n`, which the entry does
not claim. This edition states the entry's own two claims instead, for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a347840_c2

/-- Fuel-based recursion: a(n) = a((n+1)/4) if n = 3 mod 4, else 2n-1. -/
def aAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => if n % 4 = 3 then aAux k ((n + 1) / 4) else 2 * n - 1

/-- A347840 with offset 1. -/
def a (n : ℕ) : ℕ := aAux n n

/-- A004770: the positive numbers congruent to 5 modulo 8, `b(n) = 8n - 3` (offset 1). -/
def A004770 (n : ℕ) : ℕ := 8 * n - 3

/-- A065883: remove all factors of 4 from `m` (for `m ≥ 1`). -/
def A065883 (m : ℕ) : ℕ := if m ≠ 0 ∧ 4 ∣ m then A065883 (m / 4) else m
termination_by m
decreasing_by omega

/-- `a` maps onto the positive numbers congruent to 1, 3 or 7 modulo 8, and
`a(n) = (2*A065883((3*b(n)+1)/2) - 1)/3`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n % 8 = 1 ∨ a n % 8 = 3 ∨ a n % 8 = 7) ∧
    (∀ m : ℕ, 0 < m → (m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 7) → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
    (∀ n : ℕ, 1 ≤ n → a n = (2 * A065883 ((3 * A004770 n + 1) / 2) - 1) / 3) := by
  sorry

end OMA.S_oeis_a347840_c2
