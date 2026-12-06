import OMAStatements.S_mo_346449
import Mathlib

open OMA.S_mo_346449 in
theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro m n hm hn hmn A B hA hrank htr
  refine le_trans ?_ htr
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hmpos]
  have htrace := (schurHermitian hA B).trace_eq_sum_eigenvalues
  have hle : ∀ i, leastEigenvalue hm (schurHermitian hA B)
      ≤ (schurHermitian hA B).eigenvalues i := by
    intro i
    unfold leastEigenvalue
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  calc leastEigenvalue hm (schurHermitian hA B) * m
      = ∑ _i : Fin m, leastEigenvalue hm (schurHermitian hA B) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i : Fin m, (schurHermitian hA B).eigenvalues i :=
        Finset.sum_le_sum (fun i _ => hle i)
    _ = (B * A⁻¹ * B.transpose).trace := by
        rw [htrace]
        simp
