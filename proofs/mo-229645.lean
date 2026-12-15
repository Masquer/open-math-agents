import OMAStatements.S_mo_229645
import Mathlib

namespace OMA.MO229645

open OMA.S_mo_229645

open OMA.S_mo_229645

theorem main' : 
    ∀ (S : Type) [AddCommGroup S] [Module ℂ S] (B : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ) (H E : S →ₗ[ℂ] S),
      H ∘ₗ E = -(E ∘ₗ H) →
      (((∀ φ ψ, B (H φ) ψ = B φ (H ψ)) ∧ (∀ φ ψ, B (E φ) ψ = B φ (E ψ))) ∨
        ((∀ φ ψ, B (H φ) ψ = -B φ (H ψ)) ∧ (∀ φ ψ, B (E φ) ψ = -B φ (E ψ)))) →
      (∀ φ ψ, B (H (E φ)) ψ + B φ (H (E ψ)) = 0) ∧
      ∀ (D Dbar : S → S) (d : S → S → ℂ),
        (∀ φ, D φ = Dbar φ - (1 / 2 : ℂ) • H (E φ)) →
        (∀ φ ψ, d φ ψ = B (D φ) ψ + B φ (D ψ)) →
        ∀ φ ψ, d φ ψ = B (Dbar φ) ψ + B φ (Dbar ψ)
    := by
  intro S _ _ B H E hHE hcase
  have hEH : ∀ ψ : S, E (H ψ) = -(H (E ψ)) := by
    intro ψ
    have h := LinearMap.congr_fun hHE ψ
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply] at h
    rw [h, neg_neg]
  have hkey : ∀ φ ψ, B (H (E φ)) ψ + B φ (H (E ψ)) = 0 := by
    intro φ ψ
    rcases hcase with ⟨hH, hE⟩ | ⟨hH, hE⟩
    · rw [hH, hE, hEH, map_neg, neg_add_cancel]
    · rw [hH, hE, neg_neg, hEH, map_neg, neg_add_cancel]
  refine ⟨hkey, ?_⟩
  intro D Dbar d hD hd φ ψ
  have h := hkey φ ψ
  have e1 : B (Dbar φ - (1 / 2 : ℂ) • H (E φ)) ψ =
      B (Dbar φ) ψ - (1 / 2 : ℂ) * B (H (E φ)) ψ := by
    have hc : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
      rw [map_div₀, map_one, map_ofNat]
    rw [map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hc]
  have e2 : B φ (Dbar ψ - (1 / 2 : ℂ) • H (E ψ)) =
      B φ (Dbar ψ) - (1 / 2 : ℂ) * B φ (H (E ψ)) := by
    rw [map_sub, map_smul, smul_eq_mul]
  rw [hd, hD φ, hD ψ, e1, e2]
  linear_combination (-(1 / 2 : ℂ)) * h

end OMA.MO229645

theorem OMA.solution : type_of% @OMA.S_mo_229645.main := by
  exact OMA.MO229645.main'
