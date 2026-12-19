import OMAStatements.S_mo_143288
import Mathlib

namespace OMA.MO143288

open OMA.S_mo_143288

open OMA.S_mo_143288

theorem main' : 
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.lapMatrix ℝ).PosSemidef ∧ (G.lapMatrix ℝ).mulVec (fun _ => 1) = 0
    := by
  intro V _ _ G _
  exact ⟨SimpleGraph.posSemidef_lapMatrix ℝ G, SimpleGraph.lapMatrix_mulVec_const_eq_zero G⟩

end OMA.MO143288

theorem OMA.solution : type_of% @OMA.S_mo_143288.main := by
  exact OMA.MO143288.main'
