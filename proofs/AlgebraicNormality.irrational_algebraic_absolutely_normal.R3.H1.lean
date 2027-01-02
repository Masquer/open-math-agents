import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R3

-- Credit: @indexasuna (parent #438895), Formal Conjectures authors, Gemini Neon (student proof).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/438895
theorem OMA.solution :
    OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R3.H1 := by
  intro h01 x hx
  let y : ℝ := Int.fract x
  have hy_ne_zero : y ≠ 0 := by
    intro h0
    have hxeq : x = (⌊x⌋ : ℝ) := sub_eq_zero.mp (show x - (⌊x⌋ : ℝ) = 0 from h0)
    exact hx.2 ⟨(⌊x⌋ : ℚ), by simpa using hxeq.symm⟩
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg x) hy_ne_zero.symm, Int.fract_lt_one x⟩
  have hy_alg : IsAlgebraic ℚ y := by
    have hfloor : IsAlgebraic ℚ (⌊x⌋ : ℝ) := by
      have hcast : (⌊x⌋ : ℝ) = algebraMap ℚ ℝ (⌊x⌋ : ℚ) := by simp
      rw [hcast]
      exact isAlgebraic_algebraMap (⌊x⌋ : ℚ)
    exact hx.1.sub hfloor
  have hy_irr : Irrational y := hx.2.sub_intCast ⌊x⌋
  have hy_norm : NormalNumber.IsAbsolutelyNormal y :=
    h01 y hy_mem ⟨hy_alg, hy_irr⟩
  intro b hb
  have hy_b : NormalNumber.IsNormalInBase b (Int.fract x) := hy_norm b hb
  have hdigit : NormalNumber.digitSeq b x = NormalNumber.digitSeq b (Int.fract x) := by
    funext n
    simp only [NormalNumber.digitSeq, Int.fract_fract]
  unfold NormalNumber.IsNormalInBase at hy_b ⊢
  simp_rw [hdigit]
  exact hy_b
