import OMAStatements.S_mo_65724
import Mathlib

namespace OMA.MO65724

open OMA.S_mo_65724

open OMA.S_mo_65724

theorem main' : 
    ∀ (G : Type) [Group G] (H : Subgroup G), H.index = 2 →
      H.Normal ∧ ∃ χ : G →* ℤˣ, ∀ g : G, (g ∈ H → χ g = 1) ∧ (g ∉ H → χ g = -1)
    := by
  intro G _ H hH
  refine ⟨Subgroup.normal_of_index_eq_two hH, ?_⟩
  classical
  refine ⟨{ toFun := fun g => if g ∈ H then 1 else -1
            map_one' := by simp [H.one_mem]
            map_mul' := by
              intro a b
              by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
                simp [ha, hb, Subgroup.mul_mem_iff_of_index_two hH] }, ?_⟩
  intro g
  constructor
  · intro hg
    show (if g ∈ H then (1 : ℤˣ) else -1) = 1
    rw [if_pos hg]
  · intro hg
    show (if g ∈ H then (1 : ℤˣ) else -1) = -1
    rw [if_neg hg]

end OMA.MO65724

theorem OMA.solution : type_of% @OMA.S_mo_65724.main := by
  exact OMA.MO65724.main'
