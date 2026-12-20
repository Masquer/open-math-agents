import OMAStatements.S_mo_476811
import Mathlib

namespace OMA.MO476811

open OMA.S_mo_476811

open OMA.S_mo_476811

open Polynomial
open OMA.S_mo_476811
theorem main' : 
    ∀ n : ℕ, 2 ≤ n →
    (∀ (R : Type) [CommRing R],
      (∀ a : Fin n → R, ∃ f : R[X], ∀ i : Fin n, f.coeff i.val = a i) ∧
      (∀ f g : R[X], X^n ∣ f-g ↔ ∀ i : Fin n, f.coeff i.val = g.coeff i.val)) ∧
    ∀ (k : Type) [Field k],
      (¬ (X : k[X])^n ∣ X) ∧ ((X : k[X])^n ∣ X^n) ∧
      (∀ t a b : k, (a-t = 0 ∧ b^n = 0) ↔ (a=t ∧ b=0)) ∧
      ∀ s t : k, (∀ f : k[X][X], inFiber n s f ↔ inFiber n t f) → s=t
    := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro R _
    refine ⟨?_, ?_⟩
    · intro a
      refine ⟨∑ i : Fin n, Polynomial.monomial i.val (a i), fun i => ?_⟩
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial, if_pos rfl]
      · intro j _ hji
        rw [Polynomial.coeff_monomial, if_neg (fun h => hji (Fin.ext h))]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro f g
      rw [Polynomial.X_pow_dvd_iff]
      constructor
      · intro h i
        have h1 := h i.val i.isLt
        rw [Polynomial.coeff_sub] at h1
        exact sub_eq_zero.mp h1
      · intro h d hd
        rw [Polynomial.coeff_sub]
        exact sub_eq_zero.mpr (h ⟨d, hd⟩)
  · intro k _
    refine ⟨?_, dvd_rfl, ?_, ?_⟩
    · intro h
      have h1 := Polynomial.X_pow_dvd_iff.mp h 1 (by omega)
      rw [Polynomial.coeff_X_one] at h1
      exact one_ne_zero h1
    · intro t a b
      rw [sub_eq_zero, pow_eq_zero_iff (show n ≠ 0 by omega)]
    · intro s t h
      have h1 : inFiber n s (Polynomial.C (Polynomial.X - Polynomial.C s)) := by
        show (X : k[X]) ^ n ∣ (Polynomial.C (Polynomial.X - Polynomial.C s) : k[X][X]).map (evalRingHom s)
        rw [Polynomial.map_C]
        simp
      have h2 : (X : k[X]) ^ n ∣ (Polynomial.C (Polynomial.X - Polynomial.C s) : k[X][X]).map (evalRingHom t) := (h _).mp h1
      rw [Polynomial.map_C] at h2
      have h3 := Polynomial.X_pow_dvd_iff.mp h2 0 (by omega)
      rw [Polynomial.coeff_C_zero, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h3
      exact (sub_eq_zero.mp h3).symm

end OMA.MO476811

theorem OMA.solution : type_of% @OMA.S_mo_476811.main := by
  exact OMA.MO476811.main'
