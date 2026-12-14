import OMAStatements.S_mo_255272
import Mathlib

namespace OMA.MO255272

open OMA.S_mo_255272

open OMA.S_mo_255272

theorem main' : 
    ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      (Q : U →L[ℝ] U),
      (∀ x y : U, inner ℝ (Q x) y = inner ℝ x (Q y)) →
      (LinearMap.range Q.toLinearMap)ᗮ = LinearMap.ker Q.toLinearMap ∧
      (∀ x ∈ (LinearMap.ker Q.toLinearMap)ᗮ, Q x ∈ (LinearMap.ker Q.toLinearMap)ᗮ) ∧
      Function.Injective (fun x : (LinearMap.ker Q.toLinearMap)ᗮ => Q x.1)
    := by
  intro U _ _ _ Q hQ
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro h
      have h0 : inner ℝ (Q (Q x)) x = 0 := h (Q (Q x)) (LinearMap.mem_range.mpr ⟨Q x, rfl⟩)
      rw [hQ] at h0
      exact inner_self_eq_zero.mp h0
    · intro h u hu
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hu
      have h3 : Q x = 0 := h
      have h2 : inner ℝ (Q y) x = inner ℝ y (Q x) := hQ y x
      show inner ℝ (Q y) x = 0
      rw [h2, h3, inner_zero_right]
  · intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    have hu' : Q u = 0 := LinearMap.mem_ker.mp hu
    rw [← hQ, hu', inner_zero_left]
  · intro x y hxy
    have hxy' : Q x.1 = Q y.1 := hxy
    have hk : x.1 - y.1 ∈ LinearMap.ker Q.toLinearMap := by
      rw [LinearMap.mem_ker]
      show Q (x.1 - y.1) = 0
      rw [map_sub, hxy', sub_self]
    have ho : x.1 - y.1 ∈ (LinearMap.ker Q.toLinearMap)ᗮ := Submodule.sub_mem _ x.2 y.2
    have hz : x.1 - y.1 = 0 := by
      have h4 := (Submodule.mem_orthogonal _ _).mp ho _ hk
      exact inner_self_eq_zero.mp h4
    exact Subtype.ext (sub_eq_zero.mp hz)

end OMA.MO255272

theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  exact OMA.MO255272.main'
