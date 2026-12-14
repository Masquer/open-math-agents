import OMAStatements.S_mo_380999
import Mathlib

namespace OMA.MO380999

open OMA.S_mo_380999

open OMA.S_mo_380999

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (A : ℚ → Set X),
      (∀ K : Set ℚ, IsCompact K → IsGδ (⋃ q ∈ K, A q)) →
      (∃ S : ℕ → Set X, (∀ n : ℕ, IsGδ (S n)) ∧ (⋃ q : ℚ, A q) = ⋃ n : ℕ, S n) ∧
        MeasurableSet (⋃ q : ℚ, A q)
    := by
  intro X _ _ _ A hA
  have hG : ∀ q : ℚ, IsGδ (A q) := by
    intro q
    have h := hA {q} isCompact_singleton
    rw [Set.biUnion_singleton] at h
    exact h
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  refine ⟨⟨fun n => A (e n), fun n => hG (e n), ?_⟩, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
      obtain ⟨n, hn⟩ := he q
      exact Set.mem_iUnion.mpr ⟨n, by rw [hn]; exact hq⟩
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨e n, hn⟩
  · exact MeasurableSet.iUnion fun q => (hG q).measurableSet

end OMA.MO380999

theorem OMA.solution : type_of% @OMA.S_mo_380999.main := by
  exact OMA.MO380999.main'
