import OMAStatements.S_mo_282799
import Mathlib

namespace OMA.MO282799

open OMA.S_mo_282799

open OMA.S_mo_282799

open Matrix
open scoped MatrixOrder

theorem aL {R : Type} [Monoid R] {a b : R} (h : a * b = 1) (x : R) : a * (b * x) = x := by
  rw [← mul_assoc, h, one_mul]

/-- A positive definite real matrix has a positive definite square root, unique among the
positive semidefinite matrices. -/
theorem sqrt_pd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef ∧ S * S = M ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef → X * X = M → X = S := by
  have h2 : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  refine ⟨CFC.sqrt M, ?_, h2, ?_⟩
  · have h1 : (CFC.sqrt M).PosSemidef := (CFC.sqrt_nonneg M).posSemidef
    rw [h1.posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    have h3 : IsUnit (CFC.sqrt M * CFC.sqrt M).det := by
      rw [h2]
      exact (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
    rw [Matrix.det_mul] at h3
    exact isUnit_of_mul_isUnit_left h3
  · intro X hX hXX
    exact (CFC.sqrt_unique hXX hX.nonneg).symm

/-- Averaging over the finite group gives an invariant positive definite form. -/
theorem inv_form {n : ℕ} {K : Type} [Group K] [Fintype K]
    (ρ : K →* Matrix (Fin n) (Fin n) ℝ) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosDef ∧ ∀ g : K, (ρ g)ᵀ * G * ρ g = G := by
  refine ⟨∑ k : K, (ρ k)ᵀ * ρ k, ?_, ?_⟩
  · refine Matrix.posDef_sum Finset.univ_nonempty (fun k _ => ?_)
    have h := Matrix.PosDef.conjTranspose_mul_self (ρ k)
      (Matrix.mulVec_injective_of_isUnit ((Group.isUnit k).map ρ))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · intro g
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun k => ?_)
    simp only [Equiv.coe_mulRight, map_mul, Matrix.transpose_mul, mul_assoc]

theorem core {n : ℕ} {K : Type} [Group K] (Ω : Matrix (Fin n) (Fin n) ℝ)
    (hΩ : Ωᵀ = -Ω) (hΩu : IsUnit Ω.det)
    (ρ : K →* Matrix (Fin n) (Fin n) ℝ) (hρ : ∀ k : K, (ρ k)ᵀ * Ω * ρ k = Ω)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hGinv : ∀ g : K, (ρ g)ᵀ * G * ρ g = G) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ,
      J * J = -1 ∧ (∀ k : K, J * ρ k = ρ k * J) ∧ Jᵀ * Ω * J = Ω ∧ (Ω * J).PosDef := by
  -- the square root of the invariant form
  obtain ⟨S, hSpd, hSS, -⟩ := sqrt_pd G hG
  have hSt : Sᵀ = S := by
    have h := hSpd.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSpd.isUnit
  obtain ⟨Si, hSSi, hSiS, hSipd⟩ : ∃ Si : Matrix (Fin n) (Fin n) ℝ,
      S * Si = 1 ∧ Si * S = 1 ∧ Si.PosDef :=
    ⟨S⁻¹, Matrix.mul_nonsing_inv S hSdet, Matrix.nonsing_inv_mul S hSdet, hSpd.inv⟩
  have hSit : Siᵀ = Si := by
    have h := hSipd.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨Ωi, hΩΩi, hΩiΩ⟩ : ∃ Ωi : Matrix (Fin n) (Fin n) ℝ, Ω * Ωi = 1 ∧ Ωi * Ω = 1 :=
    ⟨Ω⁻¹, Matrix.mul_nonsing_inv Ω hΩu, Matrix.nonsing_inv_mul Ω hΩu⟩
  -- the skew matrix B
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, B = Si * Ω * Si := ⟨_, rfl⟩
  have hBBi : B * (S * Ωi * S) = 1 := by
    rw [hB]
    simp only [mul_assoc, aL hSiS, aL hΩΩi, hSiS]
  have hBiB : (S * Ωi * S) * B = 1 := by
    rw [hB]
    simp only [mul_assoc, aL hSSi, aL hΩiΩ, hSSi]
  have hBu : IsUnit B := ⟨⟨B, S * Ωi * S, hBBi, hBiB⟩, rfl⟩
  have hBt : Bᵀ = -B := by
    rw [hB]
    simp only [Matrix.transpose_mul, hSit, hΩ, mul_assoc, neg_mul, mul_neg]
  have hΩB : S * B * S = Ω := by
    rw [hB]
    simp only [mul_assoc, aL hSSi, hSiS, mul_one]
  -- P = -B² is positive definite
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P = -(B * B) := ⟨_, rfl⟩
  have hPpd : P.PosDef := by
    have h := Matrix.PosDef.conjTranspose_mul_self B (Matrix.mulVec_injective_of_isUnit hBu)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hBt, neg_mul] at h
    rw [hP]
    exact h
  obtain ⟨Q, hQpd, hQQ, hQuniq⟩ := sqrt_pd P hPpd
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQpd.isUnit
  obtain ⟨Qi, hQQi, hQiQ, hQipd⟩ : ∃ Qi : Matrix (Fin n) (Fin n) ℝ,
      Q * Qi = 1 ∧ Qi * Q = 1 ∧ Qi.PosDef :=
    ⟨Q⁻¹, Matrix.mul_nonsing_inv Q hQdet, Matrix.nonsing_inv_mul Q hQdet, hQpd.inv⟩
  have hQit : Qiᵀ = Qi := by
    have h := hQipd.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hBB : B * B = -(Q * Q) := by
    rw [hQQ, hP, neg_neg]
  have hBB' : ∀ x : Matrix (Fin n) (Fin n) ℝ, B * (B * x) = -(Q * (Q * x)) := fun x => by
    rw [← mul_assoc, hBB, neg_mul, mul_assoc]
  -- B commutes with Q, by uniqueness of the positive square root
  have hXpsd : (B * Qi * -B).PosSemidef := by
    have h := hQipd.posSemidef.mul_mul_conjTranspose_same B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hBt] at h
  have hXX : (B * Qi * -B) * (B * Qi * -B) = P := by
    rw [← hQQ]
    simp only [mul_assoc, mul_neg, neg_mul, neg_neg, hBB', hBB, aL hQQi, aL hQiQ]
  have hXQ : B * Qi * -B = Q := hQuniq _ hXpsd hXX
  have hBQ : B * Q = Q * B := by
    have h : Q * B = B * Q := by
      calc Q * B = (B * Qi * -B) * B := by rw [hXQ]
        _ = B * Q := by
          simp only [mul_assoc, neg_mul, mul_neg, hBB, neg_neg, aL hQiQ]
    exact h.symm
  have hBQi : B * Qi = Qi * B := by
    calc B * Qi = Qi * (Q * B) * Qi := by simp only [aL hQiQ]
      _ = Qi * (B * Q) * Qi := by rw [hBQ]
      _ = Qi * B := by simp only [mul_assoc, hQQi, mul_one]
  have hQiB' : ∀ x : Matrix (Fin n) (Fin n) ℝ, Qi * (B * x) = B * (Qi * x) := fun x => by
    rw [← mul_assoc, ← hBQi, mul_assoc]
  -- the orthogonal complex structure J0 in the S-coordinates
  obtain ⟨J0, hJ0⟩ : ∃ J0 : Matrix (Fin n) (Fin n) ℝ, J0 = -(B * Qi) := ⟨_, rfl⟩
  have hJ0sq : J0 * J0 = -1 := by
    rw [hJ0]
    simp only [mul_assoc, mul_neg, neg_mul, neg_neg, hQiB', hBB', aL hQQi, hQQi]
  have hJ0sq' : ∀ x : Matrix (Fin n) (Fin n) ℝ, J0 * (J0 * x) = -x := fun x => by
    rw [← mul_assoc, hJ0sq, neg_mul, one_mul]
  have hJ0t : J0ᵀ = -J0 := by
    rw [hJ0]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, hQit, hBt, mul_neg, neg_neg]
    exact hBQi.symm
  have hJ0B : J0 * B = B * J0 := by
    rw [hJ0]
    simp only [neg_mul, mul_neg, mul_assoc]
    rw [hBQi]
  have hJ0B' : ∀ x : Matrix (Fin n) (Fin n) ℝ, J0 * (B * x) = B * (J0 * x) := fun x => by
    rw [← mul_assoc, hJ0B, mul_assoc]
  -- the complex structure
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin n) (Fin n) ℝ, J = Si * J0 * S := ⟨_, rfl⟩
  have hJJ : J * J = -1 := by
    rw [hJ]
    simp only [mul_assoc, aL hSSi, hJ0sq', mul_neg, hSiS]
  have hJΩ : Jᵀ * Ω * J = Ω := by
    rw [hJ, ← hΩB]
    simp only [Matrix.transpose_mul, hSt, hSit, hJ0t, mul_assoc, neg_mul, mul_neg, neg_neg,
      aL hSiS, aL hSSi, hJ0B', hJ0sq']
  have hΩJ : Ω * J = S * Q * S := by
    rw [hJ, ← hΩB, hJ0]
    simp only [mul_assoc, mul_neg, neg_mul, neg_neg, aL hSSi, hBB', aL hQQi]
  have hSQS : (S * Q * S).PosDef := by
    have h := hQpd.conjTranspose_mul_mul_same (B := S)
      (Matrix.mulVec_injective_of_isUnit hSpd.isUnit)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hSt] at h
  refine ⟨J, hJJ, ?_, hJΩ, ?_⟩
  · intro k
    have hρ' : ∀ x : Matrix (Fin n) (Fin n) ℝ, (ρ k)ᵀ * (Ω * (ρ k * x)) = Ω * x := fun x => by
      rw [← mul_assoc, ← mul_assoc, hρ k]
    obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin n) (Fin n) ℝ, U = S * ρ k * Si := ⟨_, rfl⟩
    obtain ⟨Ut, hUt⟩ : ∃ Ut : Matrix (Fin n) (Fin n) ℝ, Ut = Si * (ρ k)ᵀ * S := ⟨_, rfl⟩
    have hUT : Uᵀ = Ut := by
      rw [hU, hUt]
      simp only [Matrix.transpose_mul, hSt, hSit, mul_assoc]
    have hUtU : Ut * U = 1 := by
      calc Ut * U = Si * ((ρ k)ᵀ * G * ρ k) * Si := by
            rw [hUt, hU, ← hSS]
            simp only [mul_assoc]
        _ = Si * (S * S) * Si := by rw [hGinv k, hSS]
        _ = 1 := by simp only [aL hSiS, hSSi]
    have hUUt : U * Ut = 1 := mul_eq_one_comm.1 hUtU
    have hUtBU : Ut * B * U = B := by
      rw [hUt, hU, hB]
      simp only [mul_assoc, aL hSSi, aL hSiS, hρ']
    have hBU : B * U = U * B := by
      calc B * U = U * (Ut * B * U) := by simp only [mul_assoc, aL hUUt]
        _ = U * B := by rw [hUtBU]
    have hBU' : ∀ x : Matrix (Fin n) (Fin n) ℝ, B * (U * x) = U * (B * x) := fun x => by
      rw [← mul_assoc, hBU, mul_assoc]
    have hQQU : (Q * Q) * U = U * (Q * Q) := by
      rw [hQQ, hP]
      simp only [neg_mul, mul_neg, mul_assoc, hBU, hBU']
    have hYpsd : (Ut * Q * U).PosSemidef := by
      have h := hQpd.posSemidef.conjTranspose_mul_mul_same U
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hUT] at h
    have hYY : (Ut * Q * U) * (Ut * Q * U) = P := by
      calc (Ut * Q * U) * (Ut * Q * U) = Ut * (Q * Q * U) := by
            simp only [mul_assoc, aL hUUt]
        _ = Ut * (U * (Q * Q)) := by rw [hQQU]
        _ = P := by rw [← mul_assoc, hUtU, one_mul, hQQ]
    have hYQ : Ut * Q * U = Q := hQuniq _ hYpsd hYY
    have hQU : Q * U = U * Q := by
      calc Q * U = U * (Ut * Q * U) := by simp only [mul_assoc, aL hUUt]
        _ = U * Q := by rw [hYQ]
    have hQiU : Qi * U = U * Qi := by
      calc Qi * U = Qi * (U * Q) * Qi := by simp only [mul_assoc, hQQi, mul_one]
        _ = Qi * (Q * U) * Qi := by rw [hQU]
        _ = U * Qi := by simp only [aL hQiQ]
    have hJ0U : J0 * U = U * J0 := by
      rw [hJ0]
      simp only [neg_mul, mul_neg, mul_assoc, hQiU, hBU']
    have hSr : S * ρ k = U * S := by
      rw [hU]
      simp only [mul_assoc, hSiS, mul_one]
    have hSiU : Si * U = ρ k * Si := by
      rw [hU]
      simp only [mul_assoc, aL hSiS]
    calc J * ρ k = Si * J0 * (S * ρ k) := by
          rw [hJ]
          simp only [mul_assoc]
      _ = Si * (J0 * U) * S := by
          rw [hSr]
          simp only [mul_assoc]
      _ = (Si * U) * J0 * S := by
          rw [hJ0U]
          simp only [mul_assoc]
      _ = ρ k * J := by
          rw [hSiU, hJ]
          simp only [mul_assoc]
  · rw [hΩJ]
    exact hSQS

theorem main' : 
    ∀ (n : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ),
    Ωᵀ = -Ω → IsUnit Ω.det →
    ∀ (K : Type) [Group K] [Fintype K] (ρ : K →* Matrix (Fin n) (Fin n) ℝ),
    (∀ k : K, (ρ k)ᵀ * Ω * ρ k = Ω) →
    ∃ J : Matrix (Fin n) (Fin n) ℝ,
      J * J = -1 ∧
      (∀ k : K, J * ρ k = ρ k * J) ∧
      Jᵀ * Ω * J = Ω ∧
      (Ω * J).PosDef
    := by
  intro n Ω hΩ hΩu K _ _ ρ hρ
  obtain ⟨G, hGpd, hGinv⟩ := inv_form ρ
  exact core Ω hΩ hΩu ρ hρ G hGpd hGinv

end OMA.MO282799

theorem OMA.solution : type_of% @OMA.S_mo_282799.main := by
  exact OMA.MO282799.main'
