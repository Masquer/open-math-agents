import OMAStatements.S_mo_279253
import Mathlib

namespace OMA.MO279253

open OMA.S_mo_279253

open OMA.S_mo_279253

theorem main' : 
    ∀ (k R G : Type*) [Field k] [CommRing R] [Algebra k R]
      [Group G] [Fintype G] [MulSemiringAction G R] [SMulCommClass G k R],
      (Fintype.card G : k) ≠ 0 →
        ∃ ρ : R → R,
          (∀ x : R, ∀ g : G, g • ρ x = ρ x) ∧
          (∀ a : R, (∀ g : G, g • a = a) → ρ a = a) ∧
          (∀ x y : R, ρ (x + y) = ρ x + ρ y) ∧
          (∀ a x : R, (∀ g : G, g • a = a) → ρ (a * x) = a * ρ x)
    := by
  intro k R G _ _ _ _ _ _ _ hc
  refine ⟨fun x => (Fintype.card G : k)⁻¹ • ∑ h : G, h • x, ?_, ?_, ?_, ?_⟩
  · intro x g
    show g • ((Fintype.card G : k)⁻¹ • ∑ h : G, h • x) = (Fintype.card G : k)⁻¹ • ∑ h : G, h • x
    rw [smul_comm g, Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => smul_smul g h x)
  · intro a ha
    show (Fintype.card G : k)⁻¹ • ∑ h : G, h • a = a
    rw [Finset.sum_congr rfl (fun h _ => ha h), Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro x y
    show (Fintype.card G : k)⁻¹ • ∑ h : G, h • (x + y)
      = (Fintype.card G : k)⁻¹ • ∑ h : G, h • x + (Fintype.card G : k)⁻¹ • ∑ h : G, h • y
    simp only [smul_add, Finset.sum_add_distrib]
  · intro a x ha
    show (Fintype.card G : k)⁻¹ • ∑ h : G, h • (a * x)
      = a * ((Fintype.card G : k)⁻¹ • ∑ h : G, h • x)
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [smul_mul', ha h]

end OMA.MO279253

theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  exact OMA.MO279253.main'
