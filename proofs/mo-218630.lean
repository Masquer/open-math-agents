import OMAStatements.S_mo_218630
import Mathlib

namespace OMA.MO218630

open OMA.S_mo_218630

open OMA.S_mo_218630

theorem main' : 
    ∀ (M : Type) (k : ℕ),
      (∀ x : Conf M k, permAct 1 x = x) ∧
      (∀ (σ τ : Equiv.Perm (Fin k)) (x : Conf M k),
        permAct (σ * τ) x = permAct σ (permAct τ x)) ∧
      (∀ (σ : Equiv.Perm (Fin k)) (x : Conf M k), permAct σ x = x → σ = 1) ∧
      (∀ x : Conf M k,
        Nat.card (Set.range fun σ : Equiv.Perm (Fin k) => permAct σ x) = k.factorial)
    := by
  intro M k
  have h3 : ∀ (σ : Equiv.Perm (Fin k)) (x : Conf M k), permAct σ x = x → σ = 1 := by
    intro σ x h
    have h1 : ∀ i : Fin k, x.1 (σ⁻¹ i) = x.1 i := fun i => congrFun (congrArg Subtype.val h) i
    have h2 : σ⁻¹ = 1 := by
      apply Equiv.ext
      intro i
      exact x.2 (h1 i)
    exact inv_eq_one.mp h2
  have h2 : ∀ (σ τ : Equiv.Perm (Fin k)) (x : Conf M k),
      permAct (σ * τ) x = permAct σ (permAct τ x) := by
    intro σ τ x
    apply Subtype.ext
    funext i
    show x.1 ((σ * τ)⁻¹ i) = x.1 (τ⁻¹ (σ⁻¹ i))
    simp only [mul_inv_rev, Equiv.Perm.mul_apply]
  have h1 : ∀ x : Conf M k, permAct 1 x = x := by
    intro x
    apply Subtype.ext
    funext i
    show x.1 ((1 : Equiv.Perm (Fin k))⁻¹ i) = x.1 i
    simp only [inv_one, Equiv.Perm.one_apply]
  refine ⟨h1, h2, h3, ?_⟩
  intro x
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin k) => permAct σ x) := by
    intro σ τ hστ
    have h5 : permAct σ x = permAct τ x := hστ
    have h4 : permAct (τ⁻¹ * σ) x = x := by
      rw [h2, h5, ← h2, inv_mul_cancel, h1]
    have h6 := h3 _ x h4
    exact (inv_mul_eq_one.mp h6).symm
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

end OMA.MO218630

theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  exact OMA.MO218630.main'
