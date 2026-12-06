import OMAStatements.S_mo_425670
import Mathlib

open OMA.S_mo_425670 in
theorem OMA.solution : type_of% @OMA.S_mo_425670.main := by
  intro k m A B
  have hap : ∀ (C : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ),
      (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) C).mulVecLin v
        = Sum.elim v (C.mulVec v) := by
    intro C v
    rw [Matrix.mulVecLin_apply, Matrix.fromRows_mulVec, Matrix.one_mulVec]
  have hinj : ∀ C : Matrix (Fin m) (Fin k) ℝ,
      Function.Injective (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) C).mulVecLin := by
    intro C v w hvw
    rw [hap, hap] at hvw
    funext i
    have h := congrFun hvw (Sum.inl i)
    simpa using h
  constructor
  · unfold colSpace
    rw [LinearMap.finrank_range_of_inj (hinj A)]
    exact Module.finrank_fin_fun ℝ
  · intro h
    have hall : ∀ v : Fin k → ℝ, A.mulVec v = B.mulVec v := by
      intro v
      have hmem : (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin v
          ∈ colSpace B := by
        rw [← h]
        exact LinearMap.mem_range_self _ v
      unfold colSpace at hmem
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hmem
      rw [hap, hap] at hw
      have hwv : w = v := by
        funext l
        have := congrFun hw (Sum.inl l)
        simpa using this
      subst hwv
      funext i
      have := congrFun hw (Sum.inr i)
      simpa using this.symm
    have h2 : Matrix.toLin' A = Matrix.toLin' B :=
      LinearMap.ext (fun v => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hall v])
    exact Matrix.toLin'.injective h2
