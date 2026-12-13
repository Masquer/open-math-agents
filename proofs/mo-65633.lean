import OMAStatements.S_mo_65633
import Mathlib

namespace OMA.MO65633

open OMA.S_mo_65633

open OMA.S_mo_65633

theorem main' : 
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] (E : A →ₗ[ℝ] ℝ),
      E 1 = 1 →
      (∀ X : A, 0 ≤ E (X * X)) →
      (∀ X Y : A, (E (X * Y)) ^ 2 ≤ E (X * X) * E (Y * Y)) ∧
      (∀ X : A,
        E ((X - E X • (1 : A)) * (X - E X • (1 : A))) = E (X * X) - (E X) ^ 2 ∧
        0 ≤ E (X * X) - (E X) ^ 2)
    := by
  intro A _ _ E h1 hpos
  constructor
  · intro X Y
    have hq : ∀ t : ℝ, 0 ≤ E (Y * Y) * (t * t) + 2 * E (X * Y) * t + E (X * X) := by
      intro t
      have h := hpos (X + t • Y)
      have e : (X + t • Y) * (X + t • Y) = X * X + (2 * t) • (X * Y) + (t * t) • (Y * Y) := by
        simp only [Algebra.smul_def, map_mul, map_ofNat]
        ring
      rw [e, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
      linarith
    have hd := discrim_le_zero hq
    unfold discrim at hd
    nlinarith
  · intro X
    have e : (X - E X • (1 : A)) * (X - E X • (1 : A))
        = X * X - (2 * E X) • X + (E X * E X) • (1 : A) := by
      simp only [Algebra.smul_def, map_mul, map_ofNat, mul_one]
      ring
    have h2 : E ((X - E X • (1 : A)) * (X - E X • (1 : A))) = E (X * X) - (E X) ^ 2 := by
      rw [e, map_add, map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul]
      ring
    refine ⟨h2, ?_⟩
    rw [← h2]
    exact hpos _

end OMA.MO65633

theorem OMA.solution : type_of% @OMA.S_mo_65633.main := by
  exact OMA.MO65633.main'
