import OMAStatements.S_mo_245458
import Mathlib

namespace OMA.MO245458

open OMA.S_mo_245458

open OMA.S_mo_245458

theorem main' : 
    (∀ (M : Type) [MetricSpace M] (K : Set M),
      IsCompact K → K.Nonempty → ∀ x : M, x ∉ K →
        ∃ z ∈ K, Metric.infDist x K = dist x z) ∧
    (∃ (K : Set ℝ) (x : ℝ),
      IsCompact K ∧ K.Nonempty ∧ x ∉ K ∧
        ∃ z₁ ∈ K, ∃ z₂ ∈ K, z₁ ≠ z₂ ∧
          Metric.infDist x K = dist x z₁ ∧ Metric.infDist x K = dist x z₂)
    := by
  constructor
  · intro M _ K hK hne x _
    exact hK.exists_infDist_eq_dist hne x
  · have hK : IsCompact ({-1, 1} : Set ℝ) := ((Set.finite_singleton (1 : ℝ)).insert (-1)).isCompact
    have hne : ({-1, 1} : Set ℝ).Nonempty := ⟨-1, Set.mem_insert _ _⟩
    have d1 : dist (0 : ℝ) (-1) = 1 := by
      rw [Real.dist_eq]
      norm_num
    have d2 : dist (0 : ℝ) 1 = 1 := by
      rw [Real.dist_eq]
      norm_num
    obtain ⟨z, hz, hd⟩ := hK.exists_infDist_eq_dist hne (0 : ℝ)
    have h1 : Metric.infDist (0 : ℝ) ({-1, 1} : Set ℝ) = 1 := by
      rw [hd]
      rcases hz with hz | hz
      · rw [hz]
        exact d1
      · have hz' : z = 1 := hz
        rw [hz']
        exact d2
    refine ⟨{-1, 1}, 0, hK, hne, ?_, -1, Set.mem_insert _ _, 1,
      Set.mem_insert_of_mem _ rfl, by norm_num, ?_, ?_⟩
    · intro h
      rcases h with h | h
      · norm_num at h
      · have h' : (0 : ℝ) = 1 := h
        norm_num at h'
    · rw [h1, d1]
    · rw [h1, d2]

end OMA.MO245458

theorem OMA.solution : type_of% @OMA.S_mo_245458.main := by
  exact OMA.MO245458.main'
