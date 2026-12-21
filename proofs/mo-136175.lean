import OMAStatements.S_mo_136175
import Mathlib

namespace OMA.MO136175

open OMA.S_mo_136175

open OMA.S_mo_136175

theorem main' : 
    (∀ (k : Type) [Field k] (x y : k),
      (∃ u z : k, u + x * y + z = 0 ∧ z = 0 ∧ u = 0) ↔ x = 0 ∨ y = 0) ∧
    (∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (q : K)
      (F : V →ₗ[K] V) (G : W →ₗ[K] W)
      (r : V →ₗ[K] K × K) (δ : W →ₗ[K] K),
      Function.Exact (0 : K →ₗ[K] V) r →
      Function.Exact r (fun t : K × K => t.1 - t.2) →
      Function.Exact (0 : K →ₗ[K] W) δ →
      Function.Exact δ (0 : K →ₗ[K] K) →
      (∀ v, r (F v) = r v) → (∀ u, δ (G u) = δ u) →
      (∀ w : ℤ, ¬ purityTest q F G (-4) 3 w) ∧
      (∀ w : ℤ, ¬ purityTest q ((q ^ (2 : ℤ)) • G) ((q ^ (-2 : ℤ)) • F) 3 (-4) w))
    := by
  refine ⟨?_, ?_⟩
  · intro k _ x y
    constructor
    · rintro ⟨u, z, h, rfl, rfl⟩
      rw [zero_add, add_zero] at h
      exact mul_eq_zero.mp h
    · intro h
      refine ⟨0, 0, ?_, rfl, rfl⟩
      rw [zero_add, add_zero]
      exact mul_eq_zero.mpr h
  · intro K V W _ _ _ _ _ q F G r δ h1 h2 h3 h4 hF hG
    have rinj : ∀ v : V, r v = 0 → v = 0 := by
      intro v hv
      obtain ⟨k, hk⟩ := (h1 v).mp hv
      rw [LinearMap.zero_apply] at hk
      exact hk.symm
    have dinj : ∀ u : W, δ u = 0 → u = 0 := by
      intro u hu
      obtain ⟨k, hk⟩ := (h3 u).mp hu
      rw [LinearMap.zero_apply] at hk
      exact hk.symm
    have hFid : ∀ v : V, F v = v := by
      intro v
      exact sub_eq_zero.mp (rinj (F v - v) (by rw [map_sub, hF, sub_self]))
    have hGid : ∀ u : W, G u = u := by
      intro u
      exact sub_eq_zero.mp (dinj (G u - u) (by rw [map_sub, hG, sub_self]))
    obtain ⟨v0, hv0⟩ := (h2 (1, 1)).mp (by simp)
    obtain ⟨u0, hu0⟩ := (h4 1).mp (LinearMap.zero_apply 1)
    have hv0ne : v0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hv0
      have h5 := congrArg Prod.fst hv0
      simp at h5
    have hu0ne : u0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hu0
      exact zero_ne_one hu0
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨ha, hb⟩ := hw
      have e1 := ha 0 v0 hv0ne (by rw [hFid, zpow_zero, one_smul])
      have e2 := hb 0 u0 hu0ne (by rw [hGid, zpow_zero, one_smul])
      omega
    · obtain ⟨ha, hb⟩ := hw
      have e1 := ha 2 u0 hu0ne (by rw [LinearMap.smul_apply, hGid])
      have e2 := hb (-2) v0 hv0ne (by rw [LinearMap.smul_apply, hFid])
      omega

end OMA.MO136175

theorem OMA.solution : type_of% @OMA.S_mo_136175.main := by
  exact OMA.MO136175.main'
