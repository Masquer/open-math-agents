import OMAStatements.S_mo_381019_c2
import Mathlib

namespace ScalarSLAux

/-- A real `n`-th root of `d`, when `n` is odd or `d > 0`. -/
private lemma root (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : d ≠ 0) (h : Odd n ∨ 0 < d) :
    ∃ c : ℝ, c ≠ 0 ∧ c ^ n = d := by
  have hn0 : n ≠ 0 := by omega
  rcases le_or_gt 0 d with h0 | h0
  · refine ⟨d ^ ((n : ℝ)⁻¹), ?_, Real.rpow_inv_natCast_pow h0 hn0⟩
    have : 0 < d := lt_of_le_of_ne h0 (Ne.symm hd)
    exact (Real.rpow_pos_of_pos this _).ne'
  · rcases h with ho | hp
    · refine ⟨-((-d) ^ ((n : ℝ)⁻¹)), ?_, ?_⟩
      · have : 0 < -d := by linarith
        exact neg_ne_zero.mpr (Real.rpow_pos_of_pos this _).ne'
      · rw [Odd.neg_pow ho, Real.rpow_inv_natCast_pow (by linarith) hn0, neg_neg]
    · exact absurd hp (not_lt.mpr h0.le)

end ScalarSLAux

theorem OMA.solution : type_of% @OMA.S_mo_381019_c2.main := by
  intro n hn g hg
  constructor
  · rintro ⟨s, hs, c, hc, rfl⟩
    rw [Matrix.det_smul, hs, Fintype.card_fin, mul_one]
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inr (he.pow_pos hc)
    · exact Or.inl ho
  · intro h
    obtain ⟨c, hc, hcn⟩ := ScalarSLAux.root n hn g.det hg h
    refine ⟨c⁻¹ • g, ?_, c, hc, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hcn, inv_mul_cancel₀ hg]
    · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
