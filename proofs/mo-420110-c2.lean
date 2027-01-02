import OMAStatements.S_mo_420110_c2

open Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_420110_c2.main := by
  classical
  intro n A hA
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let d (i : Fin n) : Fin n → ℂ := fun j => if j = i then 1 else 0
  let D (i : Fin n) := Matrix.diagonal (d i)
  let F (X : Matrix (Fin n) (Fin n) ℂ) := U * X * star U
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hmul (X Y : Matrix (Fin n) (Fin n) ℂ) : F X * F Y = F (X * Y) := by
    simp only [F, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU, one_mul]
  have hstar (X : Matrix (Fin n) (Fin n) ℂ) : star (F X) = F (star X) := by
    simp [F, Matrix.mul_assoc]
  have hsum (X : Fin n → Matrix (Fin n) (Fin n) ℂ) :
      (∑ i, F (X i)) = F (∑ i, X i) := by
    simp [F, Matrix.mul_sum, Matrix.sum_mul]
  refine ⟨hA.eigenvalues, fun i => F (D i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · rw [hmul]
      congr 1
      ext j k
      by_cases h : j = k
      · subst k
        by_cases hi : j = i <;> simp [D, d, Matrix.diagonal_mul_diagonal, hi]
      · simp [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h]
    · rw [hstar]
      congr 1
      ext j k
      by_cases h : j = k <;> simp [D, d, Matrix.star_apply, h, eq_comm]
  · intro i j hij
    rw [hmul]
    have hz : D i * D j = 0 := by
      ext k l
      by_cases he : k = l
      · subst l
        by_cases hk : k = i
        · subst k
          simp [D, d, Matrix.diagonal_mul_diagonal, hij]
        · simp [D, d, Matrix.diagonal_mul_diagonal, hk]
      · simp [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ he]
    simp [hz, F]
  · rw [hsum]
    have hd : (∑ i, D i) = 1 := by
      ext j k
      by_cases h : j = k
      · subst k
        simp [Matrix.sum_apply, D, d, Matrix.one_apply]
      · simp [Matrix.sum_apply, D, d, Matrix.one_apply, h]
    simpa [hd, F] using hU'
  · have hs (i : Fin n) : (hA.eigenvalues i : ℂ) • F (D i) =
        F ((hA.eigenvalues i : ℂ) • D i) := by
      simp [F, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hs]
    rw [hsum]
    have hd : (∑ i, (hA.eigenvalues i : ℂ) • D i) =
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
      ext j k
      by_cases h : j = k
      · subst k
        simp only [Matrix.sum_apply, Matrix.smul_apply, D, Matrix.diagonal_apply_eq, d, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      · simp [Matrix.sum_apply, Matrix.smul_apply, D, d, h]
    rw [hd]
    exact hA.spectral_theorem
  · intro hp i
    exact hp.eigenvalues_nonneg i
