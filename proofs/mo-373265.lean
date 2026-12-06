import OMAStatements.S_mo_373265
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373265.main) := by
  intro h
  obtain ⟨g, -, hg⟩ := h ℝ (Fin 0 → ℝ) 0 (fun y => ⟨0, Subsingleton.elim _ _⟩)
    (continuous_of_const (fun x y => Subsingleton.elim _ _))
  have h0 := hg 0
  have h1 := hg (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
  simp only [ContinuousLinearMap.zero_apply] at h0 h1
  have h2 : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) : StrongDual ℝ (StrongDual ℝ ℝ)) = 0 :=
    h1.symm.trans h0
  have h3 := congrArg (fun φ : StrongDual ℝ (StrongDual ℝ ℝ) => φ (ContinuousLinearMap.id ℝ ℝ)) h2
  simp at h3
