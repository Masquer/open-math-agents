import OMAStatements.S_mo_232708
import Mathlib

namespace OMA.MO232708

open OMA.S_mo_232708

open OMA.S_mo_232708

theorem main' : 
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (V : Type) [AddCommGroup V] [Module K V]
      (B : V →ₗ[K] V →ₗ[K] K) (h : V),
      (∀ x y, B x y = B y x) →
      0 < B h h →
      (∀ x, B h x = 0 → x ≠ 0 → B x x < 0) →
      LinearMap.ker B = ⊥ ∧ ∀ v : V, ∃ c : K, B h (v - c • h) = 0) ∧
    (∀ (K : Type) [Field K]
      (H₂ H₂d₂ : Type) [AddCommGroup H₂] [Module K H₂] [Module.Finite K H₂]
      [AddCommGroup H₂d₂] [Module K H₂d₂] [Module.Finite K H₂d₂]
      (pair : H₂ →ₗ[K] H₂d₂ →ₗ[K] K)
      (A₁ : Submodule K H₂) (A_cyc : Submodule K H₂d₂)
      (L : H₂ ≃ₗ[K] H₂d₂),
      (∀ x ∈ A₁, L x ∈ A_cyc) →
      (∀ γ ∈ A_cyc, L.symm γ ∈ A₁) →
      (∀ x ∈ A₁, (∀ y ∈ A₁, pair x (L y) = 0) → x = 0) →
      (∀ y ∈ A₁, (∀ x ∈ A₁, pair x (L y) = 0) → y = 0) →
      Module.finrank K A₁ = Module.finrank K A_cyc ∧
      (∀ x ∈ A₁, (∀ γ ∈ A_cyc, pair x γ = 0) → x = 0) ∧
      (∀ γ ∈ A_cyc, (∀ x ∈ A₁, pair x γ = 0) → γ = 0)) ∧
    (∀ (K : Type) [Field K]
      (A B : Type) [AddCommGroup A] [Module K A] [Module.Finite K A]
      [AddCommGroup B] [Module K B] [Module.Finite K B]
      (Φ : A →ₗ[K] B →ₗ[K] K),
      Module.finrank K (A ⧸ LinearMap.ker Φ) =
        Module.finrank K (B ⧸ LinearMap.ker Φ.flip) ∧
      (Module.finrank K A = Module.finrank K B →
        (LinearMap.ker Φ = ⊥ ↔ LinearMap.ker Φ.flip = ⊥)))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ V _ _ B h hsymm hpos hneg
    constructor
    · rw [LinearMap.ker_eq_bot']
      intro x hx
      by_contra hne
      have h0 : B h x = 0 := by rw [hsymm h x, hx, LinearMap.zero_apply]
      have h1 := hneg x h0 hne
      rw [hx, LinearMap.zero_apply] at h1
      exact lt_irrefl 0 h1
    · intro v
      refine ⟨B h v / B h h, ?_⟩
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos), sub_self]
  · intro K _ H₂ H₂d₂ _ _ _ _ _ _ pair A₁ A_cyc L h1 h2 h3 h4
    have hmap : A₁.map (L : H₂ →ₗ[K] H₂d₂) = A_cyc := by
      ext γ
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact h1 x hx
      · intro hγ
        exact ⟨L.symm γ, h2 γ hγ, L.apply_symm_apply γ⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmap]
      exact (LinearEquiv.finrank_map_eq L A₁).symm
    · intro x hx hxγ
      exact h3 x hx (fun y hy => hxγ (L y) (h1 y hy))
    · intro γ hγ hγx
      have hy := h4 (L.symm γ) (h2 γ hγ) (fun x hx => by
        rw [L.apply_symm_apply]
        exact hγx x hx)
      have hz : L (L.symm γ) = 0 := by rw [hy, map_zero]
      rwa [L.apply_symm_apply] at hz
  · intro K _ A B _ _ _ _ _ _ Φ
    have e1 : Module.finrank K (A ⧸ LinearMap.ker Φ) = Module.finrank K (LinearMap.range Φ) :=
      (LinearMap.quotKerEquivRange Φ).finrank_eq
    have e2 : Module.finrank K (B ⧸ LinearMap.ker Φ.flip)
        = Module.finrank K (LinearMap.range Φ.flip) :=
      (LinearMap.quotKerEquivRange Φ.flip).finrank_eq
    have e3 : (LinearMap.ker Φ).dualAnnihilator = LinearMap.range Φ.flip :=
      LinearMap.dualAnnihilator_ker_eq_range_flip
    have e4 : Module.finrank K (LinearMap.ker Φ) + Module.finrank K (LinearMap.range Φ.flip)
        = Module.finrank K A := by
      rw [← e3]
      exact Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker Φ)
    have e5 : Module.finrank K (LinearMap.range Φ) + Module.finrank K (LinearMap.ker Φ)
        = Module.finrank K A :=
      LinearMap.finrank_range_add_finrank_ker Φ
    have e6 : Module.finrank K (LinearMap.range Φ.flip) + Module.finrank K (LinearMap.ker Φ.flip)
        = Module.finrank K B :=
      LinearMap.finrank_range_add_finrank_ker Φ.flip
    refine ⟨by omega, fun hAB => ?_⟩
    constructor
    · intro hk
      have z : Module.finrank K (LinearMap.ker Φ) = 0 := Submodule.finrank_eq_zero.mpr hk
      have z' : Module.finrank K (LinearMap.ker Φ.flip) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp z'
    · intro hk
      have z : Module.finrank K (LinearMap.ker Φ.flip) = 0 := Submodule.finrank_eq_zero.mpr hk
      have z' : Module.finrank K (LinearMap.ker Φ) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp z'

end OMA.MO232708

theorem OMA.solution : type_of% @OMA.S_mo_232708.main := by
  exact OMA.MO232708.main'
