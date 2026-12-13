import OMAStatements.S_mo_34766
import Mathlib

namespace OMA.MO34766

open OMA.S_mo_34766

open OMA.S_mo_34766

theorem main' : 
    ∀ (G : Type) [Group G],
      ((∀ x y : G, x * y = y * x) ↔
        ∃ m : G × G →* G, ∀ p : G × G, m p = p.1 * p.2) ∧
      ((∀ x y : G, x * y = y * x) ↔
        ∃ i : G →* G, ∀ x : G, i x = x⁻¹)
    := by
  intro G _
  constructor
  · constructor
    · intro h
      refine ⟨{ toFun := fun p => p.1 * p.2, map_one' := by simp, map_mul' := ?_ }, fun _ => rfl⟩
      intro p q
      show p.1 * q.1 * (p.2 * q.2) = p.1 * p.2 * (q.1 * q.2)
      rw [mul_assoc, mul_assoc, ← mul_assoc q.1, h q.1 p.2, mul_assoc]
    · rintro ⟨m, hm⟩ x y
      have e := m.map_mul (1, x) (y, 1)
      simp only [hm, Prod.mk_mul_mk, one_mul, mul_one] at e
      exact e.symm
  · constructor
    · intro h
      refine ⟨{ toFun := fun x => x⁻¹, map_one' := inv_one, map_mul' := ?_ }, fun _ => rfl⟩
      intro x y
      show (x * y)⁻¹ = x⁻¹ * y⁻¹
      rw [mul_inv_rev, h]
    · rintro ⟨i, hi⟩ x y
      have e := i.map_mul x⁻¹ y⁻¹
      simp only [hi, mul_inv_rev, inv_inv] at e
      exact e.symm

end OMA.MO34766

theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  exact OMA.MO34766.main'
