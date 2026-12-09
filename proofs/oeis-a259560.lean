import OMAStatements.S_oeis_a259560
import Mathlib

namespace OMA.OEISA259560

open OMA.S_oeis_a259560

theorem key (p q k : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hk : 0 < k) (hpq : p = 2 * k * q + 1) (hkq : 2 * k ≤ q - 3) :
    IsPrimePartition (p + q) {q, p} {r | r.Prime ∧ r < p + q ∧ r ≠ q ∧ r ≠ p} := by
  have hq5 : 2 * k + 3 ≤ q := by omega
  have hq2 : 2 ≤ q := hq.two_le
  have hqp : q < p := by
    have h1 : 1 * q ≤ 2 * k * q := Nat.mul_le_mul_right q (by omega)
    omega
  refine ⟨⟨q, Set.mem_insert q {p}⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨2, ?_⟩
    show Nat.Prime 2 ∧ 2 < p + q ∧ 2 ≠ q ∧ 2 ≠ p
    exact ⟨Nat.prime_two, by omega, by omega, by omega⟩
  · rw [Set.disjoint_left]
    intro r hr hr2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    obtain ⟨_, _, h1, h2⟩ := hr2
    rcases hr with h | h
    · exact h1 h
    · exact h2 h
  · ext r
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro ((h | h) | ⟨h1, h2, _, _⟩)
      · rw [h]
        exact ⟨hq, by omega⟩
      · rw [h]
        exact ⟨hp, by omega⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases e1 : r = q
      · exact Or.inl (Or.inl e1)
      · by_cases e2 : r = p
        · exact Or.inl (Or.inr e2)
        · exact Or.inr ⟨h1, h2, e1, e2⟩
  · intro a b ha hb hab
    by_cases hb1 : b = 1
    · left
      refine ⟨q, Set.mem_insert q {p}, ⟨2 * k + 1, ?_⟩⟩
      have h1 : a = 2 * k * q + q := by omega
      rw [h1]
      ring
    · obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd hb1
      by_cases e1 : r = q
      · rw [e1] at hrb
        obtain ⟨c, hc⟩ := hrb
        by_cases hc1 : c = 1
        · left
          rw [hc1, mul_one] at hc
          have h1 : a = p := by omega
          exact ⟨p, by simp, Dvd.intro 1 (by rw [h1, mul_one])⟩
        · have hc0 : c ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hc
            omega
          obtain ⟨s, hs, hsc⟩ := Nat.exists_prime_and_dvd hc1
          have hsb : s ∣ b := by
            rw [hc]
            exact Dvd.dvd.mul_left hsc q
          by_cases f1 : s = q
          · exfalso
            rw [f1] at hsc
            obtain ⟨t, ht⟩ := hsc
            have ht0 : 0 < t := by
              rcases Nat.eq_zero_or_pos t with h0 | h0
              · rw [h0, mul_zero] at ht
                exact absurd ht hc0
              · exact h0
            have h1 : q * q ≤ b := by
              rw [hc, ht]
              exact Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right q ht0)
            have h2 : (2 * k + 3) * q ≤ q * q := Nat.mul_le_mul_right q hq5
            have h3 : (2 * k + 3) * q = 2 * k * q + 3 * q := by ring
            omega
          · by_cases f2 : s = p
            · exfalso
              rw [f2] at hsc
              have hpc : p ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hsc
              have h1 : q * p ≤ b := by
                rw [hc]
                exact Nat.mul_le_mul_left q hpc
              have h2 : 2 * p ≤ q * p := Nat.mul_le_mul_right p hq2
              omega
            · right
              have hsle : s ≤ b := Nat.le_of_dvd hb hsb
              exact ⟨s, ⟨hs, by omega, f1, f2⟩, hsb⟩
      · by_cases e2 : r = p
        · rw [e2] at hrb
          obtain ⟨c, hc⟩ := hrb
          by_cases hc1 : c = 1
          · left
            rw [hc1, mul_one] at hc
            have h1 : a = q := by omega
            exact ⟨q, Set.mem_insert q {p}, Dvd.intro 1 (by rw [h1, mul_one])⟩
          · exfalso
            have hc0 : c ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hc
              omega
            have hc2 : 2 ≤ c := by omega
            have h1 : p * 2 ≤ b := by
              rw [hc]
              exact Nat.mul_le_mul_left p hc2
            omega
        · right
          have hrle : r ≤ b := Nat.le_of_dvd hb hrb
          exact ⟨r, ⟨hr, by omega, e1, e2⟩, hrb⟩

end OMA.OEISA259560

theorem OMA.solution : type_of% @OMA.S_oeis_a259560.main := by
  intro p q k hp hq _ _ hk hpq hkq
  exact ⟨_, OMA.OEISA259560.key p q k hp hq hk hpq hkq⟩
