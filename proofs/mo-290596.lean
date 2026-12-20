import OMAStatements.S_mo_290596
import Mathlib

namespace OMA.MO290596

open OMA.S_mo_290596

open OMA.S_mo_290596

theorem main' : 
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (x : E),
    ConformalAt f x ↔ IsConformalMap (fderiv ℝ f x)
    := by
  intro E F _ _ _ _ f x
  exact conformalAt_iff_isConformalMap_fderiv

end OMA.MO290596

theorem OMA.solution : type_of% @OMA.S_mo_290596.main := by
  exact OMA.MO290596.main'
