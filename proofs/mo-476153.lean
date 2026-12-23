import OMAStatements.S_mo_476153
import Mathlib

namespace OMA.MO476153

open OMA.S_mo_476153

open OMA.S_mo_476153

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E],
    IsCompactOperator (0 : E → E) ∧
      (∀ f g : E → E, IsCompactOperator f → IsCompactOperator g → IsCompactOperator (f + g)) ∧
      (∀ (f : E → E) (u : E →L[ℂ] E), IsCompactOperator f →
        IsCompactOperator (f ∘ u) ∧ IsCompactOperator (u ∘ f))
    := by
  intro E _ _
  exact ⟨isCompactOperator_zero, fun f g hf hg => hf.add hg, fun f u hf => ⟨hf.comp_clm u, hf.clm_comp u⟩⟩

end OMA.MO476153

theorem OMA.solution : type_of% @OMA.S_mo_476153.main := by
  exact OMA.MO476153.main'
