import OMAStatements.S_mo_496970
import Mathlib

/-!
MathOverflow 496970. The quotient of the distance between the two characteristic functions at t by
exp (2 |t|) is nonnegative and at most 2, so its supremum is symmetric and satisfies the triangle
inequality; it vanishes only when the characteristic functions agree, and these determine a finite
measure. For the last claim, the entire function sending z to exp (i t z) has modulus at most
exp (2 |t|) on the disc of radius two, and its integrals are the characteristic functions at t.
-/

namespace OMA.MO496970

open OMA.S_mo_496970 MeasureTheory Complex

/-- The quotient whose supremum is the distance. -/
noncomputable def term (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)

lemma dist_eq (μ ν : ProbabilityMeasure ℝ) : fourierDist μ ν = ⨆ t : ℝ, term μ ν t := rfl

lemma term_nonneg (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : 0 ≤ term μ ν t := by
  unfold term
  positivity

lemma term_le_two (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : term μ ν t ≤ 2 := by
  unfold term
  have h1 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    calc ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖
        ≤ ‖charFun (μ : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t)
      _ = 2 := by norm_num
  have h2 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  exact (div_le_self (norm_nonneg _) h2).trans h1

lemma bdd (μ ν : ProbabilityMeasure ℝ) : BddAbove (Set.range (term μ ν)) :=
  ⟨2, by rintro _ ⟨t, rfl⟩; exact term_le_two μ ν t⟩

lemma term_le_dist (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : term μ ν t ≤ fourierDist μ ν :=
  le_ciSup (bdd μ ν) t

lemma dist_eq_zero (μ ν : ProbabilityMeasure ℝ) : fourierDist μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFun
    funext t
    have h1 : term μ ν t ≤ 0 := h ▸ term_le_dist μ ν t
    have h2 : term μ ν t = 0 := le_antisymm h1 (term_nonneg μ ν t)
    unfold term at h2
    have h3 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ = 0 := by
      rcases div_eq_zero_iff.1 h2 with h | h
      · exact h
      · exact absurd h (Real.exp_pos _).ne'
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · rintro rfl
    have h0 : ∀ t, term μ μ t = 0 := fun t => by simp [term]
    rw [dist_eq]
    simp [h0]

lemma dist_symm (μ ν : ProbabilityMeasure ℝ) : fourierDist μ ν = fourierDist ν μ := by
  rw [dist_eq, dist_eq]
  congr 1
  funext t
  unfold term
  rw [norm_sub_rev]

lemma dist_triangle (μ ν ξ : ProbabilityMeasure ℝ) :
    fourierDist μ ξ ≤ fourierDist μ ν + fourierDist ν ξ := by
  rw [dist_eq μ ξ]
  apply ciSup_le
  intro t
  have h : term μ ξ t ≤ term μ ν t + term ν ξ t := by
    unfold term
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    calc ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖
        = ‖(charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t) +
            (charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith [term_le_dist μ ν t, term_le_dist ν ξ t]

lemma dist_le_of_test (ε : ℝ) (μ ν : ProbabilityMeasure ℝ) (h : TestBound ε μ ν) :
    fourierDist μ ν ≤ ε := by
  rw [dist_eq]
  apply ciSup_le
  intro t
  unfold term
  rw [div_le_iff₀ (Real.exp_pos _)]
  have hf : DifferentiableOn ℂ (fun z : ℂ => cexp ((t : ℂ) * z * I)) (Metric.ball 0 2) := by
    fun_prop
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖cexp ((t : ℂ) * z * I)‖ ≤ Real.exp (2 * |t|) := by
    intro z hz
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hre : ((t : ℂ) * z * I).re = -(t * z.im) := by simp
    rw [hre]
    have hz' : ‖z‖ < 2 := by simpa using hz
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    calc -(t * z.im) ≤ |t * z.im| := neg_le_abs _
      _ = |t| * |z.im| := abs_mul _ _
      _ ≤ |t| * 2 := by gcongr; linarith
      _ = 2 * |t| := by ring
  have key := h _ _ hf hb
  simp only [charFun_apply_real]
  exact key

end OMA.MO496970

open OMA.S_mo_496970 OMA.MO496970 in
theorem OMA.solution : type_of% @OMA.S_mo_496970.main :=
  ⟨fun μ ν => Real.iSup_nonneg (term_nonneg μ ν), dist_eq_zero, dist_symm, dist_triangle,
    fun _ _ μ ν _ _ _ _ h => dist_le_of_test _ μ ν h⟩
