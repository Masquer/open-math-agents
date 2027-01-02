import OMAReductions.R_InverseGalois_inverse_galois_problem_R4

-- Credit: @indexasuna (parent #438903), Formal Conjectures authors, Gemini Neon (realization construction).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/438903

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R4.H1 := by
  intro G _ _ hcard
  classical
  haveI : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  haveI : Subsingleton (ℚ ≃ₐ[ℚ] ℚ) := ⟨fun f g => by
    ext x
    calc
      f x = f (algebraMap ℚ ℚ x) := rfl
      _ = algebraMap ℚ ℚ x := f.commutes x
      _ = g (algebraMap ℚ ℚ x) := (g.commutes x).symm
      _ = g x := rfl⟩
  exact { exists_realization := ⟨{
    L := ℚ
    to_field := inferInstance
    to_algebra := inferInstance
    to_isGalois := inferInstance
    iso := {
      toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ } }⟩ }
