import OMAStatements.S_mo_360295
import Mathlib

namespace OMA.MO360295

open OMA.S_mo_360295

open OMA.S_mo_360295

theorem main' : 
    ∃ (f g : EdgeMap) (h : (Bool → ℤ) →+ (Fin 4 → ℤ)),
      (∀ c, pull₀ f c - pull₀ g c = h 0) ∧
      (∀ w, pull₁ f w - pull₁ g w = delta (h w)) ∧
      ¬ IsConj (loop f) (loop g)
    := by
  refine ⟨![FreeGroup.of true, FreeGroup.of false, (FreeGroup.of true)⁻¹, (FreeGroup.of false)⁻¹], fun _ => 1,
    { toFun := fun w => ![0, w true, w true + w false, w false]
      map_zero' := by
        funext i
        fin_cases i <;> simp
      map_add' := fun x y => by
        funext i
        fin_cases i <;> simp
        ring }, ?_, ?_, ?_⟩
  · intro c
    rw [map_zero]
    funext i
    simp [OMA.S_mo_360295.pull₀]
  · intro w
    funext i
    fin_cases i <;> simp [OMA.S_mo_360295.pull₁, OMA.S_mo_360295.delta]
  · intro hc
    have e1 : OMA.S_mo_360295.loop (fun _ => (1 : FreeGroup Bool)) = 1 := by
      simp [OMA.S_mo_360295.loop]
    rw [e1, isConj_one_left] at hc
    have hl : OMA.S_mo_360295.loop ![FreeGroup.of true, FreeGroup.of false, (FreeGroup.of true)⁻¹, (FreeGroup.of false)⁻¹] = FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹ := rfl
    rw [hl] at hc
    have e2 := congrArg (FreeGroup.lift (fun b : Bool => if b then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2)) hc
    simp only [map_mul, map_inv, map_one, FreeGroup.lift_apply_of] at e2
    revert e2
    decide

end OMA.MO360295

theorem OMA.solution : type_of% @OMA.S_mo_360295.main := by
  exact OMA.MO360295.main'
