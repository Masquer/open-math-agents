import OMAStatements.S_oeis_a382074_c2
import Mathlib

namespace OMA.OEISA382074C2

open OMA.S_oeis_a382074_c2

open OMA.S_oeis_a382074_c2

theorem a382_t959 : Nat.totient 959 = 816 := by
  have h := Nat.totient_mul (show Nat.Coprime 7 137 by norm_num)
  rw [Nat.totient_prime (show Nat.Prime 7 by norm_num),
    Nat.totient_prime (show Nat.Prime 137 by norm_num)] at h
  simpa using h

theorem a382_t6435 : Nat.totient 6435 = 2880 := by
  have h1 := Nat.totient_mul (show Nat.Coprime 11 13 by norm_num)
  have h2 := Nat.totient_mul (show Nat.Coprime 5 (11 * 13) by norm_num)
  have h3 := Nat.totient_mul (show Nat.Coprime (3 ^ 2) (5 * (11 * 13)) by norm_num)
  rw [h2, h1, Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (show 0 < 2 by norm_num),
    Nat.totient_prime (show Nat.Prime 5 by norm_num),
    Nat.totient_prime (show Nat.Prime 11 by norm_num),
    Nat.totient_prime (show Nat.Prime 13 by norm_num)] at h3
  simpa using h3

theorem a382_t7394 : Nat.totient 7394 = 3696 := by
  have h := Nat.totient_mul (show Nat.Coprime 2 3697 by norm_num)
  rw [Nat.totient_prime (show Nat.Prime 2 by norm_num),
    Nat.totient_prime (show Nat.Prime 3697 by norm_num)] at h
  simpa using h

theorem a382_two : IsA065381 2 := by
  refine ⟨Nat.prime_two, fun q k hq h2 => ?_⟩
  have h3 := hq.two_le
  have h4 : 0 < 2 ^ k := by positivity
  omega

theorem a382_big : IsA065381 3697 := by
  refine ⟨by norm_num, fun q k hq h2 => ?_⟩
  have hk : k < 12 := by
    by_contra hc
    have h5 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq2 : q = 3697 - 2 ^ k := by omega
  subst hq2
  interval_cases k <;> norm_num at hq

theorem main' : ¬ (
    ∀ n : ℕ, 1 < n → a (2 * A065381 n) = 0
   ) := by
  classical
  intro h
  have hc0 : Nat.count IsA065381 2 < Nat.count IsA065381 3697 :=
    Nat.count_strict_mono a382_two (by norm_num)
  have hn : A065381 (Nat.count IsA065381 3697 + 1) = 3697 := by
    unfold A065381
    rw [Nat.add_sub_cancel]
    exact Nat.nth_count a382_big
  have key := h (Nat.count IsA065381 3697 + 1) (by omega)
  rw [hn] at key
  unfold a at key
  rw [Finset.card_eq_zero] at key
  have hx : (959 : ℕ) ∈ (Finset.Icc 1 (2 * 3697 / 2)).filter
      (fun x => Nat.totient x + Nat.totient (2 * 3697 - x) = Nat.totient (2 * 3697)) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    show Nat.totient 959 + Nat.totient (2 * 3697 - 959) = Nat.totient (2 * 3697)
    rw [show (2 * 3697 - 959 : ℕ) = 6435 by norm_num, show (2 * 3697 : ℕ) = 7394 by norm_num,
      a382_t959, a382_t6435, a382_t7394]
  rw [key] at hx
  exact absurd hx (Finset.notMem_empty _)

end OMA.OEISA382074C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382074_c2.main) := by
  exact OMA.OEISA382074C2.main'
