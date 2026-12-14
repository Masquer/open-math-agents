import OMAStatements.S_mo_495931
import Mathlib

namespace OMA.MO495931

open OMA.S_mo_495931

open OMA.S_mo_495931

theorem main' : 
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      (Subgroup.connectedComponentOfOne G).Normal ∧
      IsClosed (connectedComponent (1 : G)) ∧
      (∀ (φ : G ≃* G), Continuous φ → Continuous φ.symm →
        φ '' connectedComponent (1 : G) = connectedComponent (1 : G))
    := by
  intro G _ _ _
  refine ⟨?_, isClosed_connectedComponent, ?_⟩
  · constructor
    intro n hn g
    have hc : Continuous fun x : G => g * x * g⁻¹ := by fun_prop
    have h1 : (fun x : G => g * x * g⁻¹) '' connectedComponent (1 : G) ⊆
        connectedComponent (g * 1 * g⁻¹) := hc.image_connectedComponent_subset 1
    rw [mul_one, mul_inv_cancel] at h1
    show g * n * g⁻¹ ∈ connectedComponent (1 : G)
    exact h1 (Set.mem_image_of_mem _ hn)
  · intro φ hφ hφ'
    apply Set.Subset.antisymm
    · have h1 : ⇑φ '' connectedComponent (1 : G) ⊆ connectedComponent (φ 1) :=
        hφ.image_connectedComponent_subset 1
      rw [map_one] at h1
      exact h1
    · intro y hy
      have h2 : ⇑φ.symm '' connectedComponent (1 : G) ⊆ connectedComponent (φ.symm 1) :=
        hφ'.image_connectedComponent_subset 1
      rw [map_one] at h2
      exact ⟨φ.symm y, h2 (Set.mem_image_of_mem _ hy), φ.apply_symm_apply y⟩

end OMA.MO495931

theorem OMA.solution : type_of% @OMA.S_mo_495931.main := by
  exact OMA.MO495931.main'
