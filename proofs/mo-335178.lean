import OMAStatements.S_mo_335178
import Mathlib

namespace OMA.MO335178

open OMA.S_mo_335178

open OMA.S_mo_335178

theorem main' : 
    ∀ (ι : Type) (f : ι → (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) (c : ι → ℝ),
    Convex ℝ (⋂ i, {x : EuclideanSpace ℝ (Fin 3) | f i x ≤ c i})
    := by
  intro ι f c
  exact convex_iInter (fun i => convex_halfSpace_le (f i).isLinear (c i))

end OMA.MO335178

theorem OMA.solution : type_of% @OMA.S_mo_335178.main := by
  exact OMA.MO335178.main'
