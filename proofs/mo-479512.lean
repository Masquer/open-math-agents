import OMAStatements.S_mo_479512
import Mathlib

namespace OMA.MO479512

open OMA.S_mo_479512

open OMA.S_mo_479512

theorem mn (ι : Type) [Fintype ι] [DecidableEq ι] (bdy : ι → ℝ) (j : ι) (h1 : -1 ≤ bdy j)
    (h2 : bdy j ≤ 1) :
    massNorm (bdy + Pi.single j 1) - massNorm (bdy - Pi.single j 1) = 2 * bdy j := by
  unfold massNorm
  rw [← Finset.sum_sub_distrib]
  have e : ∀ i : ι, |(bdy + Pi.single j (1 : ℝ) : ι → ℝ) i| - |(bdy - Pi.single j (1 : ℝ) : ι → ℝ) i|
      = if i = j then 2 * bdy j else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      have p1 : |bdy i + 1| = bdy i + 1 := abs_of_nonneg (by linarith)
      have p2 : |bdy i - 1| = -(bdy i - 1) := abs_of_nonpos (by linarith)
      rw [p1, p2]
      ring
    · simp [hij]
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  simp

theorem mn2 (ι : Type) [Fintype ι] [DecidableEq ι] (bdy : ι → ℝ) (j : ι) (h1 : -1 ≤ bdy j)
    (h2 : bdy j ≤ 1) :
    massNorm (bdy + Pi.single j 1) - massNorm (bdy - Pi.single j 1) = 2 * bdy j ∧
      Real.sign (massNorm (bdy + Pi.single j 1) - massNorm (bdy - Pi.single j 1))
        = Real.sign (bdy j) := by
  have key := mn ι bdy j h1 h2
  refine ⟨key, ?_⟩
  rw [key]
  rcases lt_trichotomy (bdy j) 0 with h | h | h
  · have e2 : Real.sign (2 * bdy j) = -1 := Real.sign_of_neg (by linarith)
    rw [e2, Real.sign_of_neg h]
  · rw [h]
    simp
  · have e2 : Real.sign (2 * bdy j) = 1 := Real.sign_of_pos (by linarith)
    rw [e2, Real.sign_of_pos h]

theorem main' : 
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (bdy : ι → ℝ) (j : ι),
      -1 ≤ bdy j → bdy j ≤ 1 →
      let τ : ι → ℝ := Pi.single j 1
      massNorm (bdy + τ) - massNorm (bdy - τ) = 2 * bdy j ∧
      Real.sign (massNorm (bdy + τ) - massNorm (bdy - τ)) = Real.sign (bdy j)
    := by
  intro ι _ _ bdy j h1 h2
  exact mn2 ι bdy j h1 h2

end OMA.MO479512

theorem OMA.solution : type_of% @OMA.S_mo_479512.main := by
  exact OMA.MO479512.main'
