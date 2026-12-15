import OMAStatements.S_mo_464544
import Mathlib

namespace OMA.MO464544

open OMA.S_mo_464544

open OMA.S_mo_464544

theorem main' : 
    (∀ {U : Type} (mem : U → U → Prop),
      Collection mem → Separation mem → Replacement mem) ∧
    (∀ {U : Type} (mem : U → U → Prop),
      Replacement mem → HasEmpty mem → Separation mem) ∧
    (∃ (U : Type) (mem : U → U → Prop),
      HasEmpty mem ∧ Collection mem ∧ ¬ Separation mem ∧ ¬ Replacement mem)
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro U mem hcol hsep a φ hφ
    obtain ⟨b, hb⟩ := hcol a φ (fun x hx => (hφ x hx).exists)
    obtain ⟨c, hc⟩ := hsep b (fun y => ∃ x : U, mem x a ∧ φ x y)
    refine ⟨c, fun y => ?_⟩
    rw [hc]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · rintro ⟨x, hx, hxy⟩
      refine ⟨?_, x, hx, hxy⟩
      obtain ⟨y', hy'b, hxy'⟩ := hb x hx
      have hyy : y' = y := (hφ x hx).unique hxy' hxy
      rw [← hyy]
      exact hy'b
  · intro U mem hrep hemp a P
    obtain ⟨e, he⟩ := hemp
    by_cases hex : ∃ x0, mem x0 a ∧ P x0
    · obtain ⟨x0, hx0a, hPx0⟩ := hex
      have hfun : ∀ x : U, mem x a → ∃! y : U, (P x ∧ y = x) ∨ (¬ P x ∧ y = x0) := by
        intro x _
        by_cases hP : P x
        · refine ExistsUnique.intro x (Or.inl ⟨hP, rfl⟩) ?_
          rintro y (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd hP h
        · refine ExistsUnique.intro x0 (Or.inr ⟨hP, rfl⟩) ?_
          rintro y (⟨h, _⟩ | ⟨_, h⟩)
          · exact absurd h hP
          · exact h
      obtain ⟨b, hb⟩ := hrep a (fun x y => (P x ∧ y = x) ∨ (¬ P x ∧ y = x0)) hfun
      refine ⟨b, fun y => ?_⟩
      rw [hb]
      constructor
      · rintro ⟨x, hxa, ⟨hPx, rfl⟩ | ⟨_, rfl⟩⟩
        · exact ⟨hxa, hPx⟩
        · exact ⟨hx0a, hPx0⟩
      · rintro ⟨hya, hPy⟩
        exact ⟨y, hya, Or.inl ⟨hPy, rfl⟩⟩
    · refine ⟨e, fun x => ?_⟩
      constructor
      · intro h
        exact absurd h (he x)
      · rintro ⟨hxa, hPx⟩
        exact absurd ⟨x, hxa, hPx⟩ hex
  · refine ⟨Bool, fun _ y => y = true, Exists.intro false (fun x h => Bool.false_ne_true h), ?_, ?_, ?_⟩
    · intro a φ hφ
      exact ⟨true, fun x hx => (hφ x hx).imp fun y hy => ⟨rfl, hy⟩⟩
    · intro hsep
      obtain ⟨b, hb⟩ := hsep true (fun x => x = true)
      have h1 := (hb true).mpr ⟨rfl, rfl⟩
      have h2 := (hb false).mp h1
      exact Bool.false_ne_true h2.2
    · intro hrep
      obtain ⟨b, hb⟩ := hrep true (fun _ y => y = true)
        (fun x _ => ExistsUnique.intro true rfl (fun y hy => hy))
      have h1 := (hb true).mpr ⟨true, rfl, rfl⟩
      obtain ⟨_, _, h3⟩ := (hb false).mp h1
      exact Bool.false_ne_true h3

end OMA.MO464544

theorem OMA.solution : type_of% @OMA.S_mo_464544.main := by
  exact OMA.MO464544.main'
