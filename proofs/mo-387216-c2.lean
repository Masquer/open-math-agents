import OMAStatements.S_mo_387216_c2
import Mathlib

namespace OMA.MO387216C2

open OMA.S_mo_387216_c2

open OMA.S_mo_387216_c2

open Matrix

theorem tensor_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor A * tensor B = tensor (fun j => A j * B j) := by
  ext x y
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tensor_smul {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor (fun j => c j • A j) = (∏ j, c j) • tensor A := by
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

theorem tensor_one {n : ℕ} :
    tensor (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

def ph : Pauli → Pauli → ℂ
  | .X, .Y => Complex.I
  | .Y, .Z => Complex.I
  | .Z, .X => Complex.I
  | .Y, .X => -Complex.I
  | .Z, .Y => -Complex.I
  | .X, .Z => -Complex.I
  | _, _ => 1

theorem site (p q : Pauli) : p.mat * q.mat = ph p q • (p.letterMul q).mat := by
  cases p <;> cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ph, Pauli.mat, Pauli.letterMul, Matrix.mul_apply, Fin.sum_univ_two]

theorem psq (p : Pauli) : p.mat * p.mat = 1 := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Pauli.mat, Matrix.mul_apply, Fin.sum_univ_two]

theorem ph_prod {n : ℕ} (P Q : Fin n → Pauli) :
    ∏ j, ph (P j) (Q j) = Complex.I ^ cyclicSites P Q * (-Complex.I) ^ cyclicSites Q P := by
  have h : ∀ j, ph (P j) (Q j) =
      (if (P j = .X ∧ Q j = .Y) ∨ (P j = .Y ∧ Q j = .Z) ∨ (P j = .Z ∧ Q j = .X)
        then Complex.I else 1) *
      (if (Q j = .X ∧ P j = .Y) ∨ (Q j = .Y ∧ P j = .Z) ∨ (Q j = .Z ∧ P j = .X)
        then -Complex.I else 1) := by
    intro j
    generalize P j = p
    generalize Q j = q
    cases p <;> cases q <;> simp [ph]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, cyclicSites]

theorem smat_mul {n : ℕ} (P Q : Fin n → Pauli) :
    stringMat P * stringMat Q =
      (Complex.I ^ cyclicSites P Q * (-Complex.I) ^ cyclicSites Q P) •
        stringMat (fun j => (P j).letterMul (Q j)) := by
  have h : (fun j => (P j).mat * (Q j).mat) =
      (fun j => ph (P j) (Q j) • ((P j).letterMul (Q j)).mat) :=
    funext fun j => site (P j) (Q j)
  unfold stringMat
  rw [tensor_mul, h, tensor_smul, ph_prod]

theorem smat_sq {n : ℕ} (R : Fin n → Pauli) : stringMat R * stringMat R = 1 := by
  have h : (fun j => (R j).mat * (R j).mat) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun j => psq (R j)
  unfold stringMat
  rw [tensor_mul, h, tensor_one]

theorem smat_ne_zero {n : ℕ} (S : Fin n → Pauli) : stringMat S ≠ 0 := by
  intro hS
  have h := smat_sq S
  rw [hS, zero_mul] at h
  have h2 := congrFun (congrFun h (fun _ => (0 : Fin 2))) (fun _ => (0 : Fin 2))
  simp at h2

theorem smul_mat_zero {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (h : c • M = 0) : M = 0 := by
  have h2 : c⁻¹ • c • M = c⁻¹ • (0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by rw [h]
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h2
  exact h2

theorem scalar_string {n : ℕ} (S : Fin n → Pauli) (ν : ℂ) (hν : ν ≠ 0)
    (h : stringMat S = ν • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) :
    ∀ j, S j = Pauli.I := by
  have e2 : ∀ x : Fin n → Fin 2,
      (ν • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) x x = ν := by
    intro x
    simp
  have h0 : (∏ i, (S i).mat 0 0) = ν :=
    (congrFun (congrFun h (fun _ => (0 : Fin 2))) (fun _ => (0 : Fin 2))).trans (e2 _)
  have hIZ : ∀ j, (S j).mat 0 0 = 1 := by
    intro j
    have hne : (S j).mat 0 0 ≠ 0 := by
      intro hz
      apply hν
      rw [← h0]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hz
    revert hne
    generalize S j = p
    cases p <;> norm_num [Pauli.mat]
  have hν1 : ν = 1 := by
    rw [← h0]
    exact Finset.prod_eq_one (fun j _ => hIZ j)
  intro j
  have h1 : (∏ i, (S i).mat (if i = j then (1 : Fin 2) else 0) (if i = j then (1 : Fin 2) else 0))
      = ν :=
    (congrFun (congrFun h (fun i => if i = j then (1 : Fin 2) else 0))
      (fun i => if i = j then (1 : Fin 2) else 0)).trans (e2 _)
  have hp : (∏ i, (S i).mat (if i = j then (1 : Fin 2) else 0) (if i = j then (1 : Fin 2) else 0))
      = (S j).mat 1 1 := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp only [if_neg hij]
      exact hIZ i
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have h2 : (S j).mat 1 1 = 1 := by rw [← hp, h1, hν1]
  have h00 := hIZ j
  revert h2 h00
  generalize S j = p
  cases p <;> norm_num [Pauli.mat]

theorem uniq {n : ℕ} (R₀ R : Fin n → Pauli) (c₀ c : ℂ) (hc0 : c₀ ≠ 0)
    (h : c₀ • stringMat R₀ = c • stringMat R) : R = R₀ ∧ c = c₀ := by
  have hcne : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at h
    exact smat_ne_zero R₀ (smul_mat_zero c₀ hc0 _ h)
  have h2 : c₀ • (stringMat R₀ * stringMat R) =
      c • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
    rw [← smat_sq R, ← Matrix.smul_mul, ← Matrix.smul_mul, h]
  rw [smat_mul, smul_smul] at h2
  have hd : Complex.I ^ cyclicSites R₀ R * (-Complex.I) ^ cyclicSites R R₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
  have h3 : stringMat (fun j => (R₀ j).letterMul (R j)) =
      ((c₀ * (Complex.I ^ cyclicSites R₀ R * (-Complex.I) ^ cyclicSites R R₀))⁻¹ * c) •
        (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
    rw [← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc0 hd), one_smul]
  have h4 := scalar_string _ _ (mul_ne_zero (inv_ne_zero (mul_ne_zero hc0 hd)) hcne) h3
  have hR : R = R₀ := by
    funext j
    have hj : (R₀ j).letterMul (R j) = Pauli.I := h4 j
    revert hj
    generalize R₀ j = p
    generalize R j = q
    cases p <;> cases q <;> decide
  refine ⟨hR, ?_⟩
  rw [hR] at h
  have h5 : c₀ • (stringMat R₀ * stringMat R₀) = c • (stringMat R₀ * stringMat R₀) := by
    rw [← Matrix.smul_mul, ← Matrix.smul_mul, h]
  rw [smat_sq] at h5
  have h6 := congrFun (congrFun h5 (fun _ => (0 : Fin 2))) (fun _ => (0 : Fin 2))
  simp at h6
  exact h6.symm

theorem main' : 
    ∀ (n : ℕ) (P Q : Fin n → Pauli),
    (∀ (c : ℂ) (R : Fin n → Pauli), stringMat P * stringMat Q = c • stringMat R ↔
      (R = fun j => (P j).letterMul (Q j)) ∧
        c = Complex.I ^ cyclicSites P Q * (-Complex.I) ^ cyclicSites Q P) ∧
    (∀ k : ℂ, stringMat P * stringMat Q = k • tensor (fun j => (P j).mat * (Q j).mat) ↔ k = 1)
    := by
  intro n P Q
  have hc0 : Complex.I ^ cyclicSites P Q * (-Complex.I) ^ cyclicSites Q P ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
  constructor
  · intro c R
    constructor
    · intro h
      rw [smat_mul] at h
      exact uniq _ _ _ _ hc0 h
    · rintro ⟨rfl, rfl⟩
      exact smat_mul P Q
  · intro k
    have hM : stringMat P * stringMat Q = tensor (fun j => (P j).mat * (Q j).mat) :=
      tensor_mul _ _
    rw [← hM]
    constructor
    · intro h
      have hne : stringMat P * stringMat Q ≠ 0 := by
        rw [smat_mul]
        intro hz
        exact smat_ne_zero _ (smul_mat_zero _ hc0 _ hz)
      have h1 : ((1 : ℂ) - k) • (stringMat P * stringMat Q) = 0 := by
        rw [sub_smul, one_smul, ← h, sub_self]
      by_contra hk
      exact hne (smul_mat_zero _ (sub_ne_zero.mpr (Ne.symm hk)) _ h1)
    · rintro rfl
      rw [one_smul]

end OMA.MO387216C2

theorem OMA.solution : type_of% @OMA.S_mo_387216_c2.main := by
  exact OMA.MO387216C2.main'
