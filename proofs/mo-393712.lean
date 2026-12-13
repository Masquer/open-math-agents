import OMAStatements.S_mo_393712
import Mathlib

namespace OMA.MO393712

open OMA.S_mo_393712

open OMA.S_mo_393712

theorem main' : 
    ∀ (G : Type) [Group G] [Fintype G] (v : G × G → ℂ),
      (∀ a b : G, ‖v (a, b)‖ = 1) →
        ∀ (k : G) (ξ η : G → ℂ),
          ∑ l : G, star (twistedLeftReg v k ξ l) * twistedLeftReg v k η l =
            ∑ l : G, star (ξ l) * η l
    := by
  intro G _ _ v hv k ξ η
  have hvv : ∀ a b : G, star (v (a, b)) * v (a, b) = 1 := by
    intro a b
    have h1 : star (v (a, b)) * v (a, b) = ((Complex.normSq (v (a, b)) : ℝ) : ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj (v (a, b))
    rw [h1, Complex.normSq_eq_norm_sq, hv a b]
    norm_num
  have e : ∀ l : G, star (twistedLeftReg v k ξ l) * twistedLeftReg v k η l
      = star (ξ (k⁻¹ * l)) * η (k⁻¹ * l) := by
    intro l
    unfold twistedLeftReg
    rw [star_mul']
    calc star (v (l⁻¹, k)) * star (ξ (k⁻¹ * l)) * (v (l⁻¹, k) * η (k⁻¹ * l))
        = (star (v (l⁻¹, k)) * v (l⁻¹, k)) * (star (ξ (k⁻¹ * l)) * η (k⁻¹ * l)) := by ring
      _ = star (ξ (k⁻¹ * l)) * η (k⁻¹ * l) := by rw [hvv, one_mul]
  refine (Finset.sum_congr rfl (fun l _ => e l)).trans ?_
  exact Fintype.sum_equiv (Equiv.mulLeft k⁻¹) _ _ (fun l => rfl)

end OMA.MO393712

theorem OMA.solution : type_of% @OMA.S_mo_393712.main := by
  exact OMA.MO393712.main'
