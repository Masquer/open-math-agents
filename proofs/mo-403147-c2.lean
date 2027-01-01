import OMAStatements.S_mo_403147_c2
import Mathlib

/-!
In the field ZMod p, x^j with x^(2j) = 1 and x^j ≠ 1 is -1. An element of odd order 2j+1 is the square of x^(j+1).
A square y² has (y²)^((p-1)/2) = y^(p-1) = 1, and (p-1)/2 is odd when p ≡ 3 (mod 4). The last parts are quadratic
reciprocity combined with (2) and (3).
-/

namespace OrdEven

variable {p : ℕ} [Fact p.Prime]

lemma even_iff_neg_one (hp : p ≠ 2) (x : ZMod p) (hx : x ≠ 0) :
    Even (orderOf x) ↔ ∃ k : ℕ, 1 ≤ k ∧ x ^ k = -1 := by
  have hne : (-1 : ZMod p) ≠ 1 := by
    haveI : Fact (2 < p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
    exact ZMod.neg_one_ne_one
  constructor
  · rintro ⟨j, hj⟩
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp only [add_zero] at hj
        rw [orderOf_eq_zero_iff'] at hj
        exact absurd (ZMod.pow_card_sub_one_eq_one hx)
          (hj _ (by have := (Fact.out : p.Prime).two_le; omega))
      · exact h
    refine ⟨j, hj0, ?_⟩
    have h2 : (x ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_two, ← hj, pow_orderOf_eq_one]
    have h1 : x ^ j ≠ 1 := by
      intro h
      have := orderOf_le_of_pow_eq_one hj0 h
      omega
    rcases sq_eq_one_iff.1 h2 with h | h
    · exact absurd h h1
    · exact h
  · rintro ⟨k, hk, hxk⟩
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h2k : orderOf x ∣ 2 * k := orderOf_dvd_of_pow_eq_one (by rw [pow_mul', hxk]; simp)
    have hk' : orderOf x ∣ k := (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.symm ((Nat.coprime_two_left).2 hodd)) h2k)
    exact hne (by rw [← hxk]; exact orderOf_dvd_iff_pow_eq_one.1 hk')

lemma sq_of_odd {x : ZMod p} (h : Odd (orderOf x)) : IsSquare x := by
  obtain ⟨j, hj⟩ := h
  refine ⟨x ^ (j + 1), ?_⟩
  rw [← pow_two, ← pow_mul, show (j + 1) * 2 = orderOf x + 1 by omega, pow_succ, pow_orderOf_eq_one,
    one_mul]

lemma odd_of_sq (hp3 : p % 4 = 3) {x : ZMod p} (hx : x ≠ 0) (h : IsSquare x) : Odd (orderOf x) := by
  obtain ⟨y, rfl⟩ := h
  have hy : y ≠ 0 := by rintro rfl; simp at hx
  have hpow : (y * y) ^ (p / 2) = 1 := by
    rw [← pow_two, ← pow_mul, show 2 * (p / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hy
  have hd := orderOf_dvd_of_pow_eq_one hpow
  have hodd : Odd (p / 2) := by
    refine Nat.odd_iff.2 ?_; omega
  exact hodd.of_dvd_nat hd

end OrdEven

open OrdEven in
theorem OMA.solution : type_of% @OMA.S_mo_403147_c2.main := by
  intro q p hq hp hp2 hpq
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have P2 : ¬ IsSquare (q : ZMod p) → Even (orderOf (q : ZMod p)) := by
    intro h
    by_contra h'
    exact h (sq_of_odd (Nat.not_even_iff_odd.1 h'))
  have P3 : p % 4 = 3 → (Even (orderOf (q : ZMod p)) ↔ ¬ IsSquare (q : ZMod p)) := by
    intro h3
    refine ⟨fun he hs => ?_, P2⟩
    exact (Nat.not_even_iff_odd.2 (odd_of_sq h3 hq0 hs)) he
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have := hp.eq_one_or_self_of_dvd 2
    rcases Nat.Prime.eq_two_or_odd hp with h | h
    · exact absurd h hp2
    · omega
  refine ⟨?_, P2, P3, ?_, ?_, ?_⟩
  · rw [even_iff_neg_one hp2 _ hq0]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      add_eq_zero_iff_eq_neg]
  · intro hq1 hns
    apply P2
    rwa [(ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 hp2).not] at hns
  · intro hq3 hp1 hns
    apply P2
    rwa [(ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp1 (by omega)).not]
  · intro hq3 hp3 hs
    rw [P3 hp3, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 hq3 hpq, not_not]
    exact hs
