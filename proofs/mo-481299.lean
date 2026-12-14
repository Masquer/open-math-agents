import OMAStatements.S_mo_481299
import Mathlib

namespace OMA.MO481299

open OMA.S_mo_481299

open OMA.S_mo_481299

theorem main' : 
    ∀ (α : Type) (r : α → α → Prop) (s : α),
      Acc r s ↔ ¬ ∃ X : Set α, s ∈ X ∧ ∀ y ∈ X, ∃ z ∈ X, r z y
    := by
  intro α r s
  constructor
  · intro h
    induction h with
    | intro s _ ih =>
      rintro ⟨X, hs, hX⟩
      obtain ⟨z, hz, hrz⟩ := hX s hs
      exact ih z hrz ⟨X, hz, hX⟩
  · intro h
    by_contra hacc
    apply h
    refine ⟨{x | ¬ Acc r x}, hacc, ?_⟩
    intro y hy
    have hy' : ¬ Acc r y := hy
    by_contra hno
    apply hy'
    constructor
    intro z hz
    by_contra hz'
    exact hno ⟨z, hz', hz⟩

end OMA.MO481299

theorem OMA.solution : type_of% @OMA.S_mo_481299.main := by
  exact OMA.MO481299.main'
