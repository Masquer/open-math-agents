import OMAStatements.S_mo_224928
import Mathlib

open OMA.S_mo_224928 in
theorem OMA.solution : type_of% @OMA.S_mo_224928.main := by
  refine ⟨!![Complex.I, 0; 0, -Complex.I], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.trace_fin_two]
  · intro hc
    have hR : (!![(3 / 5 : ℂ), 4 / 5; -(4 / 5), 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ)
        ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;> norm_num
      · rw [Matrix.det_fin_two]
        simp
        norm_num
    have hR' : (!![(3 / 5 : ℂ), 4 / 5; -(4 / 5), 3 / 5] :
        Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = !![(3 / 5 : ℂ), -(4 / 5); 4 / 5, 3 / 5] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    have h := hc ⟨_, hR⟩ ⟨_, hR⟩
    have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
    simp [generator, hR', Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, map_ofNat] at h00
    norm_num at h00
