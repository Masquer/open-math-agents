import OMAStatements.S_mo_340012
import Mathlib

namespace OMA.MO340012

open OMA.S_mo_340012

theorem main' : ∀ (K : Type*) [Field K], (2 : K) ≠ 0 → ∀ s a0 a1 b0 b1 : K, s ≠ 0 →
    (∀ p, fromW s (toW s p) = p) ∧ (∀ q, toW s (fromW s q) = q) ∧
    (∀ p, OnEE s a0 a1 b0 b1 p ↔ OnW s a0 a1 b0 b1 (toW s p)) ∧
    (∀ q, OnW s a0 a1 b0 b1 q ↔ OnEE s a0 a1 b0 b1 (fromW s q)) ∧
    (∀ x0 y0 x1 y1 : K,
      toW s (x0, -y0, x1, y1) =
        ((toW s (x0, y0, x1, y1)).1, (toW s (x0, y0, x1, y1)).2.1,
          -s * (toW s (x0, y0, x1, y1)).2.2.2, -(toW s (x0, y0, x1, y1)).2.2.1 / s)) ∧
    (∀ x0 y0 x1 y1 : K,
      toW s (x0, y0, x1, -y1) =
        ((toW s (x0, y0, x1, y1)).1, (toW s (x0, y0, x1, y1)).2.1,
          s * (toW s (x0, y0, x1, y1)).2.2.2, (toW s (x0, y0, x1, y1)).2.2.1 / s)) := by
  intro K _ h2 s a0 a1 b0 b1 hs
  have h1 : ∀ p : K × K × K × K, fromW s (toW s p) = p := by
    rintro ⟨x0, y0, x1, y1⟩
    simp only [fromW, toW, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | (field_simp; ring)
  have h2' : ∀ q : K × K × K × K, toW s (fromW s q) = q := by
    rintro ⟨u0, u1, v0, v1⟩
    simp only [fromW, toW, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | (field_simp; ring)
  have h4 : ∀ q : K × K × K × K, OnW s a0 a1 b0 b1 q ↔ OnEE s a0 a1 b0 b1 (fromW s q) := by
    rintro ⟨u0, u1, v0, v1⟩
    simp only [OnW, OnEE, fromW]
    constructor
    · rintro ⟨e1, e2⟩
      exact ⟨by linear_combination e1 + s * e2, by linear_combination e1 - s * e2⟩
    · rintro ⟨e0, e1⟩
      constructor
      · have h : (2 : K) * (v0 ^ 2 + s ^ 2 * v1 ^ 2) =
            2 * (u0 ^ 3 + 3 * s ^ 2 * u0 * u1 ^ 2 + a0 * u0 + a1 * s ^ 2 * u1 + b0) := by
          linear_combination e0 + e1
        exact mul_left_cancel₀ h2 h
      · have h : (2 * s) * (2 * v0 * v1) =
            (2 * s) * (s ^ 2 * u1 ^ 3 + 3 * u0 ^ 2 * u1 + a0 * u1 + a1 * u0 + b1) := by
          linear_combination e0 - e1
        exact mul_left_cancel₀ (mul_ne_zero h2 hs) h
  refine ⟨h1, h2', fun p => ?_, h4, ?_, ?_⟩
  · have h := h4 (toW s p)
    rw [h1 p] at h
    exact h.symm
  · intro x0 y0 x1 y1
    simp only [toW, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | (field_simp; ring)
  · intro x0 y0 x1 y1
    simp only [toW, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | (field_simp; ring)

end OMA.MO340012

theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  exact OMA.MO340012.main'
