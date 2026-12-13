import OMAStatements.S_mo_319179
import Mathlib

namespace OMA.MO319179

open OMA.S_mo_319179

open OMA.S_mo_319179

theorem main' : 
    ∀ (X : Type) (R : X → X → X → Prop),
      (∀ x x' : X, ∃ y : X, R x x' y) →
      ∀ A : Set X, A.Countable →
        ∃ B : Set X, B.Countable ∧ A ⊆ B ∧ ∀ x ∈ B, ∀ x' ∈ B, ∃ y ∈ B, R x x' y
    := by
  intro X R hR A hA
  choose f hf using hR
  obtain ⟨Bn, hB0, hBs⟩ : ∃ Bn : ℕ → Set X, Bn 0 = A ∧
      ∀ n, Bn (n + 1) = Bn n ∪ Set.image2 f (Bn n) (Bn n) :=
    ⟨fun n => Nat.rec (motive := fun _ => Set X) A (fun _ S => S ∪ Set.image2 f S S) n,
      rfl, fun _ => rfl⟩
  have hc : ∀ n, (Bn n).Countable := by
    intro n
    induction n with
    | zero =>
      rw [hB0]
      exact hA
    | succ n ih =>
      rw [hBs]
      exact ih.union (ih.image2 ih f)
  have hmono : Monotone Bn := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hBs]
    exact fun y hy => Or.inl hy
  refine ⟨⋃ n, Bn n, Set.countable_iUnion hc, ?_, ?_⟩
  · intro a ha
    exact Set.mem_iUnion.mpr ⟨0, by rw [hB0]; exact ha⟩
  · intro x hx x' hx'
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx'
    refine ⟨f x x', Set.mem_iUnion.mpr ⟨max n m + 1, ?_⟩, hf x x'⟩
    rw [hBs]
    exact Or.inr (Set.mem_image2_of_mem (hmono (le_max_left n m) hn) (hmono (le_max_right n m) hm))

end OMA.MO319179

theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  exact OMA.MO319179.main'
