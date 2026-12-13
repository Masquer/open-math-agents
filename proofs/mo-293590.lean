import OMAStatements.S_mo_293590
import Mathlib

namespace OMA.MO293590

open OMA.S_mo_293590

open OMA.S_mo_293590

theorem main' : 
    ∀ (G X : Type) [Group G] [TopologicalSpace X] [T2Space X] [MulAction G X]
      [ContinuousConstSMul G X],
      IsClosed {x : X | ∀ g : G, g • x = x} ∧
      (CompactSpace X → IsCompact {x : X | ∀ g : G, g • x = x})
    := by
  intro G X _ _ _ _ _
  have hc : IsClosed {x : X | ∀ g : G, g • x = x} := by
    have e : {x : X | ∀ g : G, g • x = x} = ⋂ g : G, {x : X | g • x = x} := by
      ext x
      simp
    rw [e]
    exact isClosed_iInter (fun g => isClosed_eq (continuous_const_smul g) continuous_id)
  exact ⟨hc, fun _ => hc.isCompact⟩

end OMA.MO293590

theorem OMA.solution : type_of% @OMA.S_mo_293590.main := by
  exact OMA.MO293590.main'
