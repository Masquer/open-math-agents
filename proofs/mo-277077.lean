import OMAStatements.S_mo_277077
import Mathlib

namespace OMA.MO277077

open OMA.S_mo_277077

open OMA.S_mo_277077

theorem main' : 
    ∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (g : F → G) (f' : E →L[ℝ] F) (g' : F →L[ℝ] G) (x : E),
    HasFDerivAt f f' x → HasFDerivAt g g' (f x) →
    HasFDerivAt (g ∘ f) (g'.comp f') x
    := by
  intro E F G _ _ _ _ _ _ f g f1 g1 x hf hg
  exact hg.comp x hf

end OMA.MO277077

theorem OMA.solution : type_of% @OMA.S_mo_277077.main := by
  exact OMA.MO277077.main'
