import OMAStatements.S_mo_264852
import Mathlib

open OMA.S_mo_264852 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  intro n m A B C hA hC hCu
  have hCi : C⁻¹.PosSemidef := hC.inv
  have hstar : ∀ (k : ℕ) (w : Fin k → ℝ), star w = w := fun k w => by
    ext i
    simp
  have hsplit : ∀ x : Fin n → ℝ, (A + B * C⁻¹ * Bᵀ) *ᵥ x = A *ᵥ x + B *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
    intro x
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro hM x hAx hBx
    apply Matrix.eq_zero_of_mulVec_eq_zero hM.ne_zero
    rw [hsplit, hAx, hBx, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  · intro hker
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h1 : v ⬝ᵥ (A *ᵥ v) + (Bᵀ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ v)) = 0 := by
      have h2 : v ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ v) = 0 := by rw [hMv, dotProduct_zero]
      rw [hsplit, dotProduct_add, Matrix.dotProduct_mulVec v B, ← Matrix.mulVec_transpose] at h2
      exact h2
    have h3 : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
      have h := hA.dotProduct_mulVec_nonneg v
      rwa [hstar] at h
    have h4 : 0 ≤ (Bᵀ *ᵥ v) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ v)) := by
      have h := hCi.dotProduct_mulVec_nonneg (Bᵀ *ᵥ v)
      rwa [hstar] at h
    have h5 : A *ᵥ v = 0 := by
      apply (hA.dotProduct_mulVec_zero_iff v).1
      rw [hstar]
      linarith
    have h6 : C⁻¹ *ᵥ (Bᵀ *ᵥ v) = 0 := by
      apply (hCi.dotProduct_mulVec_zero_iff (Bᵀ *ᵥ v)).1
      rw [hstar]
      linarith
    have h7 : Bᵀ *ᵥ v = 0 := by
      have h8 : C *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ v)) = Bᵀ *ᵥ v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCu, Matrix.one_mulVec]
      rw [← h8, h6, Matrix.mulVec_zero]
    exact hv (hker v h5 h7)
