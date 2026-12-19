import OMAStatements.S_mo_220421
import Mathlib

namespace OMA.MO220421

open OMA.S_mo_220421

open OMA.S_mo_220421

theorem main' : 
    (∀ (n : ℕ) (z : Fin n → ℂ),
        (Matrix.vandermonde z).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i)) ∧
      (∀ (n : ℕ) (z : Fin n → ℂ), Function.Injective z → (Matrix.vandermonde z).det ≠ 0) ∧
      (∀ (G : Type) [Group G] (f : G → ℂ),
        (∀ g h : G, f (g * h * g⁻¹) = f h) → ∀ g h : G, f (g * h) = f (h * g))
    := by
  refine ⟨fun n z => Matrix.det_vandermonde z, fun n z hz => Matrix.det_vandermonde_ne_zero_iff.mpr hz, ?_⟩
  intro G _ f hf g h
  have e := hf h (g * h)
  have e2 : h * (g * h) * h⁻¹ = h * g := by group
  rw [e2] at e
  exact e.symm

end OMA.MO220421

theorem OMA.solution : type_of% @OMA.S_mo_220421.main := by
  exact OMA.MO220421.main'
