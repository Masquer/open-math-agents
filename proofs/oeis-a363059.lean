import OMAStatements.S_oeis_a363059
import Mathlib

/-!
OEIS A363059, assuming Dickson's conjecture as given.

Apply the conjecture to the forms `n`, `2 n + 1`, `18 n + 1`. No prime divides all the values:
at `n = 1` they are `1, 3, 19`, and at `n = 2` they are `2, 5, 37`. So there are infinitely many
primes `n ≥ 5` with `p = 2 n + 1` and `q = 18 n + 1` prime. For such `n` put `k = 2 p q`. Then
`k^2 = 2^2 p^2 q^2` has `27` divisors, and `φ(k) = (p - 1)(q - 1) = 36 n^2 = 2^2 3^2 n^2` has `27`
divisors as well, because `2, 3, n` are distinct primes. Distinct `n` give distinct `k`.
-/

namespace OMA.A363059

lemma card_div_sq (p : ℕ) (hp : p.Prime) : (p ^ 2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hp 2, Finset.card_map, Finset.card_range]

lemma card_div_three (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : (p ^ 2 * (q ^ 2 * r ^ 2)).divisors.card = 27 := by
  have c1 : Nat.Coprime (q ^ 2) (r ^ 2) := Nat.Coprime.pow 2 2 ((Nat.coprime_primes hq hr).2 hqr)
  have c2 : Nat.Coprime (p ^ 2) (q ^ 2 * r ^ 2) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hq).2 hpq))
      (Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hr).2 hpr))
  rw [Nat.Coprime.card_divisors_mul c2, Nat.Coprime.card_divisors_mul c1, card_div_sq p hp,
    card_div_sq q hq, card_div_sq r hr]

end OMA.A363059

open OMA.S_oeis_a363059 OMA.A363059 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363059.main := by
  intro hD
  have hpos : ∀ i : Fin 3, 0 < ![1, 2, 18] i ∧ Nat.gcd (![1, 2, 18] i) (![0, 1, 1] i) = 1 := by
    intro i
    fin_cases i <;> decide
  have hloc : ∀ p, p.Prime → ∃ n, ∀ i : Fin 3, ¬ p ∣ ![1, 2, 18] i * n + ![0, 1, 1] i := by
    intro p hp
    by_cases h : p = 3 ∨ p = 19
    · refine ⟨2, fun i => ?_⟩
      rcases h with rfl | rfl <;> fin_cases i <;> decide
    · refine ⟨1, fun i hdvd => ?_⟩
      fin_cases i
      · have h1 : p ∣ 1 := hdvd
        exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
      · have h1 : p ∣ 3 := hdvd
        exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h1))
      · have h1 : p ∣ 19 := hdvd
        exact h (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1))
  have hinf := (hD ![1, 2, 18] ![0, 1, 1] hpos hloc).sdiff (Set.finite_le_nat 4)
  refine (hinf.image (f := fun n => 2 * ((2 * n + 1) * (18 * n + 1))) ?_).mono ?_
  · intro x _ y _ hxy
    have hxy' : 2 * ((2 * x + 1) * (18 * x + 1)) = 2 * ((2 * y + 1) * (18 * y + 1)) := hxy
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 : (2 * x + 1) * (18 * x + 1) < (2 * y + 1) * (18 * y + 1) :=
        Nat.mul_lt_mul'' (by omega) (by omega)
      omega
    · have h1 : (2 * y + 1) * (18 * y + 1) < (2 * x + 1) * (18 * x + 1) :=
        Nat.mul_lt_mul'' (by omega) (by omega)
      omega
  · rintro _ ⟨n, ⟨hn, hn4⟩, rfl⟩
    have h0 : (1 * n + 0).Prime := hn 0
    rw [one_mul, add_zero] at h0
    have h1 : (2 * n + 1).Prime := hn 1
    have h2 : (18 * n + 1).Prime := hn 2
    have hn5 : 4 < n := Nat.lt_of_not_le hn4
    refine ⟨by positivity, ?_⟩
    have hsq : (2 * ((2 * n + 1) * (18 * n + 1))) ^ 2
        = 2 ^ 2 * ((2 * n + 1) ^ 2 * (18 * n + 1) ^ 2) := by ring
    have c12 : Nat.Coprime (2 * n + 1) (18 * n + 1) := (Nat.coprime_primes h1 h2).2 (by omega)
    have c2 : Nat.Coprime 2 ((2 * n + 1) * (18 * n + 1)) :=
      Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two h1).2 (by omega))
        ((Nat.coprime_primes Nat.prime_two h2).2 (by omega))
    have hφ : Nat.totient (2 * ((2 * n + 1) * (18 * n + 1))) = 2 ^ 2 * (3 ^ 2 * n ^ 2) := by
      rw [Nat.totient_mul c2, Nat.totient_mul c12, Nat.totient_two, Nat.totient_prime h1,
        Nat.totient_prime h2, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
    rw [hsq, hφ, card_div_three 2 (2 * n + 1) (18 * n + 1) Nat.prime_two h1 h2 (by omega) (by omega)
      (by omega), card_div_three 2 3 n Nat.prime_two Nat.prime_three h0 (by norm_num) (by omega)
      (by omega)]
