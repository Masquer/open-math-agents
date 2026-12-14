import OMAStatements.S_mo_487375
import Mathlib

namespace OMA.MO487375

open OMA.S_mo_487375

open OMA.S_mo_487375

theorem main' : 
    ∀ (K V : Type) [CommRing K] [AddCommGroup V] [Module K V] (r : ℕ)
      (g : V ≃ₗ[K] V) (σ : Equiv.Perm (Fin r))
      (x : PiTensorProduct K (fun _ : Fin r => V)),
      PiTensorProduct.map (fun _ : Fin r => g.toLinearMap)
        (PiTensorProduct.reindex K (fun _ : Fin r => V) σ x) =
      PiTensorProduct.reindex K (fun _ : Fin r => V) σ
        (PiTensorProduct.map (fun _ : Fin r => g.toLinearMap) x)
    := by
  intro K V _ _ _ r g σ x
  exact PiTensorProduct.map_reindex (fun _ : Fin r => g.toLinearMap) σ x

end OMA.MO487375

theorem OMA.solution : type_of% @OMA.S_mo_487375.main := by
  exact OMA.MO487375.main'
