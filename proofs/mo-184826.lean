import OMAStatements.S_mo_184826
import Mathlib

namespace OMA.MO184826

open OMA.S_mo_184826

open OMA.S_mo_184826

open OMA.S_mo_184826
theorem main' : 
    (∀ (R : Type) [CommRing R] (p q : R × R), rel p q ↔ invariants p = invariants q) ∧
    (∀ (R : Type) [CommRing R] (x z : R),
      (∃ p, invariants p = (x,z)) ↔ (∃ y, z = x*y)) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k],
      let ε : k × k := (0,1)
      mul2 ε (0,0) = (0,0) ∧ mul2 ε (1,0) = ε ∧
      ¬ ∃ x y : k × k × k, first x = ε ∧ second x = ε ∧
        first (mul3 x y) = (0,0) ∧ second (mul3 x y) = ε)
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p q
    constructor
    · rintro ⟨h1, h2⟩
      refine Prod.ext h1 ?_
      show p.1 * p.2 = q.1 * q.2
      rw [← h1]
      linear_combination h2
    · intro h
      have h1 : p.1 = q.1 := (Prod.ext_iff.mp h).1
      have h2 : p.1 * p.2 = q.1 * q.2 := (Prod.ext_iff.mp h).2
      refine ⟨h1, ?_⟩
      rw [← h1] at h2
      linear_combination h2
  · intro R _ x z
    constructor
    · rintro ⟨p, hp⟩
      have h1 : p.1 = x := congrArg Prod.fst hp
      have h2 : p.1 * p.2 = z := congrArg Prod.snd hp
      exact ⟨p.2, by rw [← h2, h1]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(x, y), rfl⟩
  · intro k _ _ ε
    refine ⟨?_, ?_, ?_⟩
    · show ((0 : k) * 0, (0 : k) * 0 + 1 * 0) = (0, 0)
      simp
    · show ((0 : k) * 1, (0 : k) * 0 + 1 * 1) = (0, 1)
      simp
    · rintro ⟨x, y, h1, h2, h3, h4⟩
      have a1 : x.1 = 0 := congrArg Prod.fst h1
      have a2 : x.2.1 = 1 := congrArg Prod.snd h1
      have a3 : x.2.2 = 1 := congrArg Prod.snd h2
      have b1 : x.1 * y.2.1 + x.2.1 * y.1 = 0 := congrArg Prod.snd h3
      have b2 : x.1 * y.2.2 + x.2.2 * y.1 = 1 := congrArg Prod.snd h4
      rw [a1, a2, zero_mul, zero_add, one_mul] at b1
      rw [a1, a3, zero_mul, zero_add, one_mul, b1] at b2
      exact zero_ne_one b2

end OMA.MO184826

theorem OMA.solution : type_of% @OMA.S_mo_184826.main := by
  exact OMA.MO184826.main'
