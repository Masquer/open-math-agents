import OMAStatements.S_mo_415067_c2
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_415067_c2.main := by
  intro k _
  refine ⟨?_, ?_⟩
  · intro B _ _ α hα
    constructor
    · intro hfin
      exact IsIntegral.of_finite k[X] α
    · intro hint
      have hfg := hint.fg_adjoin_singleton
      rw [hα, Algebra.top_toSubmodule] at hfg
      exact Module.Finite.of_fg_top hfg
  · intro hint
    obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (K := RatFunc k)).mp hint
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have h1 : algebraMap k[X] (RatFunc k) (X * p) = algebraMap k[X] (RatFunc k) 1 := by
      rw [map_mul, hp, RatFunc.algebraMap_X, map_one, mul_inv_cancel₀ hX]
    have h2 : X * p = 1 := IsFractionRing.injective k[X] (RatFunc k) h1
    exact Polynomial.not_isUnit_X (isUnit_iff_exists_inv.mpr ⟨p, h2⟩)
