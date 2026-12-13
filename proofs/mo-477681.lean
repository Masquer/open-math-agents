import OMAStatements.S_mo_477681
import Mathlib

namespace OMA.MO477681

open OMA.S_mo_477681

open OMA.S_mo_477681

theorem main' : 
    ∀ (F : Type) [NormedField F] (n : ℕ),
      ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) F),
        H.Normal ∧
        ∀ g : Matrix.GeneralLinearGroup (Fin n) F, g ∈ H ↔ ‖g.val.det‖ = 1
    := by
  intro F _ n
  let N : Subgroup Fˣ :=
    { carrier := {u | ‖(u : F)‖ = 1}
      mul_mem' := by
        intro a b (ha : ‖(a : F)‖ = 1) (hb : ‖(b : F)‖ = 1)
        show ‖((a * b : Fˣ) : F)‖ = 1
        rw [Units.val_mul, norm_mul, ha, hb, mul_one]
      one_mem' := by
        show ‖((1 : Fˣ) : F)‖ = 1
        rw [Units.val_one, norm_one]
      inv_mem' := by
        intro a (ha : ‖(a : F)‖ = 1)
        show ‖((a⁻¹ : Fˣ) : F)‖ = 1
        rw [Units.val_inv_eq_inv_val, norm_inv, ha, inv_one] }
  exact ⟨N.comap Matrix.GeneralLinearGroup.det, inferInstance, fun g => Iff.rfl⟩

end OMA.MO477681

theorem OMA.solution : type_of% @OMA.S_mo_477681.main := by
  exact OMA.MO477681.main'
