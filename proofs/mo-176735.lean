import OMAStatements.S_mo_176735
import Mathlib

namespace OMA.MO176735

open OMA.S_mo_176735

open OMA.S_mo_176735

theorem main' : 
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.lapMatrix ℝ).IsSymm ∧ (G.lapMatrix ℝ).PosSemidef
    := by
  intro V _ _ G _
  exact ⟨SimpleGraph.isSymm_lapMatrix ℝ G, SimpleGraph.posSemidef_lapMatrix ℝ G⟩

end OMA.MO176735

theorem OMA.solution : type_of% @OMA.S_mo_176735.main := by
  exact OMA.MO176735.main'
