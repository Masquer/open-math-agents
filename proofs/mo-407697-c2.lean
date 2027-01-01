import OMAStatements.S_mo_407697_c2
import Mathlib

namespace MO407697Aux

open Pell Matrix OMA.S_mo_407697_c2

variable {d : ℤ}

def A (s : Solution₁ d) : Matrix (Fin 2) (Fin 2) ℤ := !![s.x, d * s.y; s.y, s.x]

lemma A_mul (s t : Solution₁ d) : A s * A t = A (s * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, Solution₁.x_mul, Solution₁.y_mul] <;> ring

lemma A_one : A (1 : Solution₁ d) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A]

lemma A_neg (s : Solution₁ d) : A (-s) = -A s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Solution₁.x_neg, Solution₁.y_neg]

def φ (d : ℤ) : Solution₁ d →* GL (Fin 2) ℤ where
  toFun s := ⟨A s, A s⁻¹, by rw [A_mul, mul_inv_cancel, A_one], by rw [A_mul, inv_mul_cancel, A_one]⟩
  map_one' := by ext : 1; simp [A_one]
  map_mul' s t := by ext : 1; simp [A_mul]

lemma φ_val (s : Solution₁ d) : ((φ d s : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = A s := rfl

lemma φ_injective : Function.Injective (φ d) := by
  intro s t h
  have h' : A s = A t := by rw [← φ_val, ← φ_val, h]
  have hx := congrFun (congrFun h' 0) 0
  have hy := congrFun (congrFun h' 1) 0
  simp [A] at hx hy
  exact Solution₁.ext hx hy

lemma A_pres (s : Solution₁ d) : (A s)ᵀ * Q d * A s = Q d := by
  have hp := s.prop
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hp | linear_combination (-d) * hp

end MO407697Aux

open Pell Matrix OMA.S_mo_407697_c2 MO407697Aux in
theorem OMA.solution : type_of% @OMA.S_mo_407697_c2.main := by
  intro d hd hsq
  obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare hd hsq
  have hR : Rᵀ * Q d * R = Q d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hRR : R * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨a₁.x, a₁.y, φ d a₁, a₁.prop, ha₁.2.1, rfl, ?_, ?_⟩
  · intro n hn
    constructor
    · intro h
      rw [← map_zpow, ← map_one (φ d)] at h
      exact hn ((ha₁.zpow_eq_one_iff n).1 (φ_injective h))
    · intro h
      have : φ d (a₁ ^ n) = φ d (-(a₁ ^ (0:ℤ))) := by
        rw [map_zpow, h]
        ext : 1
        rw [φ_val, zpow_zero, A_neg, A_one]
        simp
      exact ha₁.zpow_ne_neg_zpow (φ_injective this)
  intro M
  constructor
  · intro hM
    have e := fun i j => congrFun (congrFun hM i) j
    have e00 := e 0 0
    have e01 := e 0 1
    have e11 := e 1 1
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
    set a := M 0 0
    set b := M 0 1
    set c := M 1 0
    set f := M 1 1
    have hprop : a ^ 2 - d * c ^ 2 = 1 := by linear_combination e00
    have hdet : (a * f - b * c) ^ 2 = 1 := by
      have : d * ((a * f - b * c) ^ 2 - 1) = 0 := by
        linear_combination (-(b * b) + d * f * f) * e00 - e11 + (a * b - d * c * f) * e01
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hd.ne'
      · linarith
    let s : Solution₁ d := Solution₁.mk a c hprop
    obtain ⟨n, hn⟩ := ha₁.eq_zpow_or_neg_zpow s
    have hM0 : M = !![a, b; c, f] := Matrix.eta_fin_two M
    have key : ∃ k : ℕ, k < 2 ∧ M = A s * R ^ k := by
      have : (a * f - b * c - 1) * (a * f - b * c + 1) = 0 := by linear_combination hdet
      rcases mul_eq_zero.1 this with h | h
      · have h1 : a * f - b * c = 1 := by linarith
        have hb : b = d * c := by linear_combination (-b) * e00 + (d * c) * h1 + a * e01
        have hf : f = a := by linear_combination (-f) * e00 + a * h1 + c * e01
        refine ⟨0, by norm_num, ?_⟩
        rw [hM0, pow_zero, mul_one, hb, hf]
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, s]
      · have h1 : a * f - b * c = -1 := by linarith
        have hb : b = -(d * c) := by linear_combination (-b) * e00 + (d * c) * h1 + a * e01
        have hf : f = -a := by linear_combination (-f) * e00 + a * h1 + c * e01
        refine ⟨1, by norm_num, ?_⟩
        rw [hM0, pow_one, hb, hf]
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, s, R, Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨k, hk, hMk⟩ := key
    have hg : ((φ d a₁ ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = A (a₁ ^ n) := by
      rw [← map_zpow, φ_val]
    rcases hn with hn | hn
    · refine ⟨n, 1, k, Or.inl rfl, hk, ?_⟩
      rw [hMk, hg, one_smul, ← hn]
    · refine ⟨n, -1, k, Or.inr rfl, hk, ?_⟩
      rw [hMk, hg, neg_one_smul, ← A_neg, ← hn]
  · rintro ⟨n, ε, k, hε, hk, rfl⟩
    have hg : ((φ d a₁ ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = A (a₁ ^ n) := by
      rw [← map_zpow, φ_val]
    rw [hg]
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have h1 : (ε • A (a₁ ^ n))ᵀ * Q d * (ε • A (a₁ ^ n)) = Q d := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hεε,
        one_smul, A_pres]
    interval_cases k
    · rw [pow_zero, mul_one, h1]
    · rw [pow_one, Matrix.transpose_mul]
      have e : Rᵀ * (ε • A (a₁ ^ n))ᵀ * Q d * (ε • A (a₁ ^ n) * R) =
          Rᵀ * ((ε • A (a₁ ^ n))ᵀ * Q d * (ε • A (a₁ ^ n))) * R := by
        simp only [Matrix.mul_assoc]
      rw [e, h1, hR]
