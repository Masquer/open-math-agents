import OMAStatements.S_mo_254860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254860.main := by
  intro G K _ _ A χ hχ b hb hact
  refine ⟨LinearMap.mulLeft K b, ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    simp only [LinearMap.mulLeft_apply] at hxy
    exact mul_left_cancel₀ hb hxy
  · intro y
    refine ⟨b⁻¹ * y, ?_⟩
    simp only [LinearMap.mulLeft_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  · intro g x
    simp only [LinearMap.mulLeft_apply]
    rw [A.act_mulK, hact]
    ring
