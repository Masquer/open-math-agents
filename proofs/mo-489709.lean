import OMAStatements.S_mo_489709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489709.main := by
  intro X _ k hk u hu D hD
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (Fin (0 + 1)) := (inferInstance : Subsingleton (Fin 1))
    refine ⟨1, one_pos, by simp, fun _ _ => 0, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · intro x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
  · have key : ∀ x y : Fin (n + 1),
        dist (fun i : Fin n => dist (u x) (u i.castSucc))
          (fun i : Fin n => dist (u y) (u i.castSucc)) = dist (u x) (u y) := by
      intro x y
      apply le_antisymm
      · rw [dist_pi_le_iff dist_nonneg]
        intro i
        rw [Real.dist_eq]
        exact abs_dist_sub_le (u x) (u y) (u i.castSucc)
      · by_cases hxy : x = y
        · subst hxy
          simp
        · by_cases hx : x = Fin.last n
          · have hy : y ≠ Fin.last n := fun h => hxy (hx.trans h.symm)
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hy
            refine le_trans ?_ (dist_le_pi_dist _ _ j)
            rw [Real.dist_eq]
            simp
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hx
            refine le_trans ?_ (dist_le_pi_dist _ _ j)
            rw [Real.dist_eq]
            simp [dist_comm]
    refine ⟨n, hn, by omega, fun x i => dist (u x) (u i.castSucc), ?_, ?_⟩
    · intro x y hxy
      have h0 : dist (u x) (u y) = 0 := by
        rw [← key x y]
        exact dist_eq_zero.mpr hxy
      exact hu (dist_eq_zero.mp h0)
    · intro x y
      rw [key x y]
      exact ⟨le_rfl, le_mul_of_one_le_left dist_nonneg hD.le⟩
