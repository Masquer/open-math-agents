import OMAStatements.S_mo_420637
import Mathlib

open OMA.S_mo_420637 in
theorem OMA.solution : type_of% @OMA.S_mo_420637.main := by
  have key : ∀ v : Mat, v ∈ zariskiClosure (orbit 1) := by
    intro v
    show ∀ f : MvPolynomial (Fin 2 × Fin 2) ℂ,
      (∀ w ∈ orbit 1, MvPolynomial.eval (fun ij => w ij.1 ij.2) f = 0) →
      MvPolynomial.eval (fun ij => v ij.1 ij.2) f = 0
    intro f hf
    have hfd : f * (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)
        - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero]
      by_cases hdet : x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0) = 0
      · have h0 : MvPolynomial.eval x (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)
            - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) = 0 := by
          simpa using hdet
        rw [h0, mul_zero]
      · have hw : (Matrix.of fun i j => x (i, j) : Mat).det ≠ 0 := by
          rw [Matrix.det_fin_two]
          simpa using hdet
        have hmem : (Matrix.of fun i j => x (i, j) : Mat) ∈ orbit 1 :=
          ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hw, mul_one _⟩
        have h0 := hf _ hmem
        have hx : (fun ij : Fin 2 × Fin 2 =>
            (Matrix.of fun i j => x (i, j) : Mat) ij.1 ij.2) = x := by
          funext ij
          rfl
        rw [hx] at h0
        rw [h0, zero_mul]
    have hd : (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)
        - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) :
          MvPolynomial (Fin 2 × Fin 2) ℂ) ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval
        (fun ij : Fin 2 × Fin 2 => if ij.1 = ij.2 then (1 : ℂ) else 0)) h0
      simp at h1
    have hf0 : f = 0 := (mul_eq_zero.mp hfd).resolve_right hd
    rw [hf0, map_zero]
  refine ⟨key 0, fun t => !![1, t; 0, 0], fun t => key _, ?_⟩
  rintro s t ⟨g, hg⟩
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  rw [h00, one_mul] at h01
  exact h01
