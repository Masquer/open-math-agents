import OMAStatements.S_mo_334100
import Mathlib

namespace OMA.MO334100

open OMA.S_mo_334100

open OMA.S_mo_334100

theorem main' : 
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (f' : E ≃L[ℝ] F) (a : E), HasStrictFDerivAt f (f' : E →L[ℝ] F) a →
      ∃ g : F → E, g (f a) = a ∧ (∀ᶠ x in nhds a, g (f x) = x) ∧
        (∀ᶠ y in nhds (f a), f (g y) = y) ∧
          HasStrictFDerivAt g (f'.symm : F →L[ℝ] E) (f a)
    := by
  intro E F _ _ _ _ _ _ f f' a hf
  exact ⟨hf.localInverse f f' a, hf.localInverse_apply_image, hf.eventually_left_inverse,
    hf.eventually_right_inverse, hf.to_localInverse⟩

end OMA.MO334100

theorem OMA.solution : type_of% @OMA.S_mo_334100.main := by
  exact OMA.MO334100.main'
