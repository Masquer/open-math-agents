import OMAStatements.S_mo_381245
import Mathlib

namespace OMA.MO381245

open Polynomial

theorem sep {K : Type*} [Field K] (γ π : K) (h : (3 : K) * π ^ 2 ≠ 0) :
    (C γ * X ^ 4 + C π * X : K[X]).Separable := by
  rw [Polynomial.separable_def]
  have hd : derivative (C γ * X ^ 4 + C π * X : K[X]) = 4 * C γ * X ^ 3 + C π := by
    rw [derivative_add, derivative_C_mul, derivative_C_mul, derivative_X_pow, derivative_X]
    have h4 : (C ((4 : ℕ) : K) : K[X]) = 4 := by
      rw [Nat.cast_ofNat]
      exact map_ofNat C 4
    rw [h4]
    norm_num
    ring
  rw [hd]
  refine ⟨C (3 * π ^ 2)⁻¹ * (-16 * C γ * X ^ 2),
    C (3 * π ^ 2)⁻¹ * (3 * C π + 4 * C γ * X ^ 3), ?_⟩
  have e1 : C (3 * π ^ 2)⁻¹ * (-16 * C γ * X ^ 2) * (C γ * X ^ 4 + C π * X) +
      C (3 * π ^ 2)⁻¹ * (3 * C π + 4 * C γ * X ^ 3) * (4 * C γ * X ^ 3 + C π) =
      C (3 * π ^ 2)⁻¹ * (3 * C π ^ 2 : K[X]) := by ring
  rw [e1]
  have e2 : (3 * C π ^ 2 : K[X]) = C (3 * π ^ 2) := by
    rw [C_mul, C_pow, map_ofNat C 3]
  rw [e2, ← C_mul, inv_mul_cancel₀ h, C_1]

theorem core (p : ℕ) [hF : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    ∃ f : Polynomial ℤ_[p],
      f.natDegree = 4 ∧ (f.map PadicInt.Coe.ringHom).Separable ∧ f.eval 0 = 0 ∧
      ∀ (x : ℤ_[p]) (y : ℚ_[p]), y ^ 2 = ((f.eval x : ℤ_[p]) : ℚ_[p]) →
        PadicInt.toZMod x = 0 := by
  have hp : p.Prime := hF.out
  obtain ⟨u, hu⟩ : ∃ u : ZMod p, ¬ IsSquare u :=
    FiniteField.exists_nonsquare (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hu0 : u ≠ 0 := by
    intro h0
    apply hu
    rw [h0]
    exact ⟨0, by simp⟩
  have hval : u.val ≠ 0 := fun h => hu0 ((ZMod.val_eq_zero u).mp h)
  have hc : ((u.val : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hval
  have hp0 : ((p : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨C ((u.val : ℕ) : ℤ_[p]) * X ^ 4 + C ((p : ℕ) : ℤ_[p]) * X, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X_pow 4 _ hc
    · rw [natDegree_C_mul_X_pow 4 _ hc, natDegree_C_mul_X _ hp0]
      norm_num
  · have e : (C ((u.val : ℕ) : ℤ_[p]) * X ^ 4 + C ((p : ℕ) : ℤ_[p]) * X).map PadicInt.Coe.ringHom =
        C (PadicInt.Coe.ringHom ((u.val : ℕ) : ℤ_[p])) * X ^ 4 +
          C (PadicInt.Coe.ringHom ((p : ℕ) : ℤ_[p])) * X := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
    rw [e]
    apply sep
    have h1 : PadicInt.Coe.ringHom ((p : ℕ) : ℤ_[p]) ≠ 0 := by
      rw [map_natCast]
      exact Nat.cast_ne_zero.mpr hp.ne_zero
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h1)
  · simp
  · intro x y hy
    have hev : (C ((u.val : ℕ) : ℤ_[p]) * X ^ 4 + C ((p : ℕ) : ℤ_[p]) * X).eval x =
        ((u.val : ℕ) : ℤ_[p]) * x ^ 4 + ((p : ℕ) : ℤ_[p]) * x := by simp
    rw [hev] at hy
    have hnorm : ‖y‖ ≤ 1 := by
      have h1 : ‖y‖ ^ 2 ≤ 1 := by
        rw [← norm_pow, hy]
        exact PadicInt.norm_le_one _
      by_contra hgt
      push_neg at hgt
      nlinarith [norm_nonneg y]
    obtain ⟨y', hy'⟩ : ∃ y' : ℤ_[p], (y' : ℚ_[p]) = y := ⟨⟨y, hnorm⟩, rfl⟩
    have h2 : y' ^ 2 = ((u.val : ℕ) : ℤ_[p]) * x ^ 4 + ((p : ℕ) : ℤ_[p]) * x := by
      apply PadicInt.ext
      rw [PadicInt.coe_pow, hy']
      exact hy
    have h3 := congrArg PadicInt.toZMod h2
    rw [map_pow, map_add, map_mul, map_mul, map_pow, map_natCast, map_natCast, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val] at h3
    by_contra ht
    apply hu
    refine ⟨PadicInt.toZMod y' / PadicInt.toZMod x ^ 2, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 ht))]
    linear_combination -h3

end OMA.MO381245

theorem OMA.solution : type_of% @OMA.S_mo_381245.main := by
  intro B
  obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes (B + 3)
  haveI hF : Fact (Nat.Prime p) := ⟨hp⟩
  exact ⟨p, hF, by omega, OMA.MO381245.core p (by omega)⟩
