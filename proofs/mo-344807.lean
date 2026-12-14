import OMAStatements.S_mo_344807
import Mathlib

namespace OMA.MO344807

open OMA.S_mo_344807

open OMA.S_mo_344807

theorem main' : 
    (∀ (k K V : Type) [Field k] [Field K] [Algebra k K]
      [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
      [MulAction (K ≃ₐ[k] K) V],
      (∀ (σ : K ≃ₐ[k] K) (u v : V), σ • (u + v) = σ • u + σ • v) →
      (∀ (σ : K ≃ₐ[k] K) (a : K) (v : V), σ • (a • v) = (σ a) • (σ • v)) →
      ∃ S : Submodule k V, ∀ v : V, v ∈ S ↔ ∀ σ : K ≃ₐ[k] K, σ • v = v) ∧
    (∀ (k K V W : Type) [Field k] [Field K] [Algebra k K]
      [AddCommGroup V] [Module K V] [MulAction (K ≃ₐ[k] K) V]
      [AddCommGroup W] [Module K W] [MulAction (K ≃ₐ[k] K) W]
      (f : V →ₗ[K] W),
      (∀ (σ : K ≃ₐ[k] K) (v : V), f (σ • v) = σ • f v) →
      ∀ v : V, (∀ σ : K ≃ₐ[k] K, σ • v = v) → ∀ σ : K ≃ₐ[k] K, σ • f v = f v)
    := by
  constructor
  · intro k K V _ _ _ _ _ _ _ _ hadd hsm
    have hzero : ∀ σ : K ≃ₐ[k] K, σ • (0 : V) = 0 := by
      intro σ
      have h := hadd σ 0 0
      rw [add_zero] at h
      have h2 : σ • (0 : V) + σ • (0 : V) = σ • (0 : V) + 0 := by
        rw [add_zero]
        exact h.symm
      exact add_left_cancel h2
    exact ⟨{ carrier := {v : V | ∀ σ : K ≃ₐ[k] K, σ • v = v}
             add_mem' := by
               intro a b ha hb σ
               rw [hadd, ha σ, hb σ]
             zero_mem' := hzero
             smul_mem' := by
               intro c v hv σ
               rw [← algebraMap_smul K c v, hsm, hv σ, σ.commutes] }, fun v => Iff.rfl⟩
  · intro k K V W _ _ _ _ _ _ _ _ _ f hf v hv σ
    rw [← hf, hv σ]

end OMA.MO344807

theorem OMA.solution : type_of% @OMA.S_mo_344807.main := by
  exact OMA.MO344807.main'
