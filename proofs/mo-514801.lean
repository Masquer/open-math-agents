import OMAStatements.S_mo_514801
import Mathlib

namespace OMA.MO514801

open OMA.S_mo_514801

open OMA.S_mo_514801

theorem main' : 
    model original ∧ model blowup ∧
    (∀ p, inside e d p → inside d f p → p.1 = p.2) ∧
    ray blowup d ∧ ¬ ray original d
    := by
  have hb : ∀ (F : OMA.S_mo_514801.V → OMA.S_mo_514801.V → Prop) (p : OMA.S_mo_514801.V), OMA.S_mo_514801.ray F p → (-1 : Int) + OMA.S_mo_514801.boundary F p = 0 := by
    intro F p hp
    unfold OMA.S_mo_514801.boundary
    by_cases h1 : p = OMA.S_mo_514801.e ∨ p = OMA.S_mo_514801.f
    · rw [if_pos h1]
      norm_num
    · rw [if_neg h1, if_pos hp]
      norm_num
  have hin0 : ∀ p : OMA.S_mo_514801.V, OMA.S_mo_514801.inside OMA.S_mo_514801.e OMA.S_mo_514801.f p := by
    intro p
    simp only [OMA.S_mo_514801.inside, OMA.S_mo_514801.e, OMA.S_mo_514801.f]
    exact ⟨p.1, p.2, by omega, by omega⟩
  have hin1 : ∀ p : OMA.S_mo_514801.V, OMA.S_mo_514801.inside OMA.S_mo_514801.e OMA.S_mo_514801.d p ↔ p.2 ≤ p.1 := by
    intro p
    simp only [OMA.S_mo_514801.inside, OMA.S_mo_514801.e, OMA.S_mo_514801.d]
    constructor
    · rintro ⟨i, j, h1, h2⟩
      omega
    · intro h
      exact ⟨p.1 - p.2, p.2, by omega, by omega⟩
  have hin2 : ∀ p : OMA.S_mo_514801.V, OMA.S_mo_514801.inside OMA.S_mo_514801.d OMA.S_mo_514801.f p ↔ p.1 ≤ p.2 := by
    intro p
    simp only [OMA.S_mo_514801.inside, OMA.S_mo_514801.d, OMA.S_mo_514801.f]
    constructor
    · rintro ⟨i, j, h1, h2⟩
      omega
    · intro h
      exact ⟨p.1, p.2 - p.1, by omega, by omega⟩
  have m1 : OMA.S_mo_514801.model OMA.S_mo_514801.original := by
    unfold OMA.S_mo_514801.model
    refine ⟨fun p => ⟨OMA.S_mo_514801.e, OMA.S_mo_514801.f, ⟨rfl, rfl⟩, hin0 p⟩, ?_, ⟨fun _ => 0, ?_⟩, fun p hp => hb _ p hp⟩
    · rintro a b ⟨rfl, rfl⟩
      rfl
    · rintro a b ⟨rfl, rfl⟩
      refine ⟨0, 0, fun p => ⟨?_, fun _ => hin0 p, fun _ => ?_⟩⟩
      · show 0 * p.1 + 0 * p.2 ≤ 0
        omega
      · show (0 : Nat) = 0 * p.1 + 0 * p.2
        omega
  have m2 : OMA.S_mo_514801.model OMA.S_mo_514801.blowup := by
    unfold OMA.S_mo_514801.model
    refine ⟨fun p => ?_, ?_, ⟨fun p => max p.1 p.2, ?_⟩, fun p hp => hb _ p hp⟩
    · rcases le_total p.2 p.1 with h | h
      · exact ⟨OMA.S_mo_514801.e, OMA.S_mo_514801.d, Or.inl ⟨rfl, rfl⟩, (hin1 p).mpr h⟩
      · exact ⟨OMA.S_mo_514801.d, OMA.S_mo_514801.f, Or.inr ⟨rfl, rfl⟩, (hin2 p).mpr h⟩
    · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
    · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨1, 0, fun p => ?_⟩
        have e1 : 1 * p.1 + 0 * p.2 = p.1 := by omega
        rw [e1, hin1 p]
        exact ⟨le_max_left _ _, max_eq_left_iff⟩
      · refine ⟨0, 1, fun p => ?_⟩
        have e2 : 0 * p.1 + 1 * p.2 = p.2 := by omega
        rw [e2, hin2 p]
        exact ⟨le_max_right _ _, max_eq_right_iff⟩
  refine ⟨m1, m2, fun p h1 h2 => ?_, ?_, ?_⟩
  · have a1 := (hin1 p).mp h1
    have a2 := (hin2 p).mp h2
    omega
  · exact ⟨OMA.S_mo_514801.e, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨_, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

end OMA.MO514801

theorem OMA.solution : type_of% @OMA.S_mo_514801.main := by
  exact OMA.MO514801.main'
