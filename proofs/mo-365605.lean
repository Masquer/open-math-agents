import OMAStatements.S_mo_365605
import Mathlib

namespace OMA.MO365605

open OMA.S_mo_365605

open OMA.S_mo_365605

theorem main' : 
    ∀ (X Y : Type) [TopologicalSpace X] (f : X → Y),
      IsLocallyConstant f →
      (∀ (s : Set X), IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s, f x = f y) ∧
      (∀ x : X, ∀ y ∈ connectedComponent x, f y = f x) ∧
      (Nonempty X → ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, f x = f y)
    := by
  intro X Y _ f hf
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x hx y hy
    exact hf.apply_eq_of_isPreconnected hs hx hy
  · intro x y hy
    exact hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  · rintro ⟨x⟩
    refine ⟨{a | f a = f x}, hf.isOpen_fiber (f x), ⟨x, rfl⟩, ?_⟩
    intro a ha b hb
    have h1 : f a = f x := ha
    have h2 : f b = f x := hb
    rw [h1, h2]

end OMA.MO365605

theorem OMA.solution : type_of% @OMA.S_mo_365605.main := by
  exact OMA.MO365605.main'
