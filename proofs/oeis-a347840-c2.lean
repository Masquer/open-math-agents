import OMAStatements.S_oeis_a347840_c2

-- Upstream: lefttosolve statements/oeis-a347840-c2.lean (declaration OMA.S_oeis_a347840_c2.main)
-- Credit: @TataSatyaPratheek
-- Residues: aAux returns 1 (fuel 0) or 2n - 1 with n ≢ 3 (mod 4), which is 7, 1, 3 (mod 8) for
-- n ≡ 0, 1, 2. Onto: for m ≡ 1, 3, 7 (mod 8), n = (m + 1)/2 has n ≢ 3 (mod 4), so a(n) = 2n - 1 = m.
-- Formula: (3 b(n) + 1)/2 = 4 (3n - 1); for n = 4q + 3, 3n - 1 = 4 (3 (q + 1) - 1), and otherwise
-- 4 ∤ 3n - 1 and (2 (3n - 1) - 1)/3 = 2n - 1. Fuel n suffices since (n + 1)/4 ≤ n - 1.

namespace OMA.P_oeis_a347840_c2

open OMA.S_oeis_a347840_c2

theorem res (k : ℕ) : ∀ n, 1 ≤ n → aAux k n % 8 = 1 ∨ aAux k n % 8 = 3 ∨ aAux k n % 8 = 7 := by
  induction k with
  | zero => intro n _; left; rfl
  | succ k ih =>
    intro n hn
    simp only [aAux]
    split_ifs with h
    · exact ih _ (by omega)
    · omega

theorem rem_eq (m : ℕ) :
    A065883 m = if m ≠ 0 ∧ 4 ∣ m then A065883 (m / 4) else m := by
  rw [A065883]

theorem formula (k : ℕ) : ∀ n, 1 ≤ n → n ≤ k → aAux k n = (2 * A065883 (3 * n - 1) - 1) / 3 := by
  induction k with
  | zero => intro n hn hk; omega
  | succ k ih =>
    intro n hn hk
    simp only [aAux]
    split_ifs with h
    · rw [ih _ (by omega) (by omega), rem_eq (3 * n - 1), if_pos ⟨by omega, by omega⟩,
        show (3 * n - 1) / 4 = 3 * ((n + 1) / 4) - 1 by omega]
    · rw [rem_eq (3 * n - 1), if_neg (by omega)]
      omega

end OMA.P_oeis_a347840_c2

open OMA.P_oeis_a347840_c2 OMA.S_oeis_a347840_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347840_c2.main := by
  refine ⟨fun n hn => res n n hn, fun m hm hres => ?_, fun n hn => ?_⟩
  · refine ⟨(m + 1) / 2, by omega, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, (m + 1) / 2 = k + 1 := ⟨(m + 1) / 2 - 1, by omega⟩
    unfold a
    rw [hk]
    simp only [aAux]
    rw [if_neg (by omega)]
    omega
  · unfold a A004770
    rw [formula n n hn le_rfl, rem_eq ((3 * (8 * n - 3) + 1) / 2), if_pos ⟨by omega, by omega⟩,
      show (3 * (8 * n - 3) + 1) / 2 / 4 = 3 * n - 1 by omega]
