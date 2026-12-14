import OMAStatements.S_mo_496657
import Mathlib

namespace OMA.MO496657

open OMA.S_mo_496657

open OMA.S_mo_496657

theorem main' : 
    ∀ (M : ℤ → Type) [∀ k, AddCommGroup (M k)],
      (∃ m : ℤ, Subsingleton (DirectSum ℤ (fun n : ℤ => M (m - n)))) →
      ∀ k : ℤ, Subsingleton (M k)
    := by
  rintro M _ ⟨m, hm⟩ k
  have h : ∀ n : ℤ, Subsingleton (M (m - n)) := by
    intro n
    refine ⟨fun x y => ?_⟩
    apply DirectSum.of_injective (β := fun n : ℤ => M (m - n)) n
    exact Subsingleton.elim _ _
  have hk := h (m - k)
  rwa [sub_sub_cancel] at hk

end OMA.MO496657

theorem OMA.solution : type_of% @OMA.S_mo_496657.main := by
  exact OMA.MO496657.main'
