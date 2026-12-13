import OMAStatements.S_mo_102831
import Mathlib

namespace OMA.MO102831

open OMA.S_mo_102831

open OMA.S_mo_102831

open Matrix

theorem main' : 
    ∀ {R : Type*} [CommRing R] (d : ℕ)
      (g g₁ g₂ : GeneralLinearGroup (Fin d) R)
      (S M U : Matrix (Fin d) (Fin d) R),
      (S.IsSymm → (congAct g S).IsSymm) ∧
      congAct (1 : GeneralLinearGroup (Fin d) R) S = S ∧
      congAct (g₁ * g₂) S = congAct g₁ (congAct g₂ S) ∧
      (congAct g S).det = g.val.det ^ 2 * S.det ∧
      (M * Mᵀ).IsSymm ∧
      (g.val * M) * (g.val * M)ᵀ = congAct g (M * Mᵀ) ∧
      (U * Uᵀ = 1 → (M * U) * (M * U)ᵀ = M * Mᵀ)
    := by
  intro R _ d g g₁ g₂ S M U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hS
    show (g.val * S * g.valᵀ)ᵀ = g.val * S * g.valᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
      Matrix.mul_assoc]
  · show (1 : GeneralLinearGroup (Fin d) R).val * S * (1 : GeneralLinearGroup (Fin d) R).valᵀ = S
    simp
  · show (g₁ * g₂).val * S * (g₁ * g₂).valᵀ = g₁.val * (g₂.val * S * g₂.valᵀ) * g₁.valᵀ
    rw [Units.val_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · show (g.val * S * g.valᵀ).det = g.val.det ^ 2 * S.det
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  · show (M * Mᵀ)ᵀ = M * Mᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · show (g.val * M) * (g.val * M)ᵀ = g.val * (M * Mᵀ) * g.valᵀ
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · intro hU
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]

end OMA.MO102831

theorem OMA.solution : type_of% @OMA.S_mo_102831.main := by
  exact OMA.MO102831.main'
