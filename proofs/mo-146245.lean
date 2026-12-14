import OMAStatements.S_mo_146245
import Mathlib

namespace OMA.MO146245

open OMA.S_mo_146245

open OMA.S_mo_146245

lemma aux (x : ℝ) (n : ℕ) (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 ∨ x = -1 := by
  have h1 : |x| ^ n = 1 := by rw [← abs_pow, h, abs_one]
  have h2 : |x| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg x) hn).mp h1
  exact (abs_eq zero_le_one).mp h2

theorem main' : 
    (∀ (x : ℝ) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1 ∨ x = -1) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V], Module.finrank ℝ V = 1 →
      ∀ (f : V ≃ₗ[ℝ] V) (n : ℕ), n ≠ 0 → f ^ n = 1 →
        (∀ v : V, f v = v) ∨ (∀ v : V, f v = -v))
    := by
  refine ⟨aux, ?_⟩
  intro V _ _ hV f n hn hf
  obtain ⟨v0, hv0, hspan⟩ := finrank_eq_one_iff'.mp hV
  obtain ⟨c, hc⟩ := hspan (f v0)
  have hpow : ∀ k : ℕ, (f ^ k) v0 = c ^ k • v0 := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ k ih =>
      rw [pow_succ, LinearEquiv.mul_apply, ← hc, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have h1 : c ^ n • v0 = v0 := by
    rw [← hpow n, hf]
    rfl
  have h2 : c ^ n = 1 := by
    have h3 : (c ^ n - 1) • v0 = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · linarith
    · exact absurd h hv0
  have hall : ∀ w : V, f w = c • w := by
    intro w
    obtain ⟨d, hd⟩ := hspan w
    rw [← hd, map_smul, ← hc, smul_comm]
  rcases aux c n hn h2 with h | h
  · left
    intro v
    rw [hall v, h, one_smul]
  · right
    intro v
    rw [hall v, h, neg_one_smul]

end OMA.MO146245

theorem OMA.solution : type_of% @OMA.S_mo_146245.main := by
  exact OMA.MO146245.main'
