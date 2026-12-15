import OMAStatements.S_mo_442863
import Mathlib

namespace OMA.MO442863

open OMA.S_mo_442863

open OMA.S_mo_442863

open MeasureTheory Filter Topology
theorem main' : 
    ∀ (n : ℕ) (μ : Fin n → Measure (Fin n → ℝ)) (ν₁ ν₂ : Measure (Fin n → ℝ)),
      IsFiniteMeasure ν₁ → IsFiniteMeasure ν₂ →
      (∀ π : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 π → HasCompactSupport π →
        ∑ j, ∫ x, fderiv ℝ π x (Pi.single j 1) ∂(μ j) = ∫ x, π x ∂ν₁ - ∫ x, π x ∂ν₂) →
      ∀ (πs : ℕ → (Fin n → ℝ) → ℝ) (π : (Fin n → ℝ) → ℝ),
        (∀ k, ContDiff ℝ 1 (πs k)) → (∀ k, HasCompactSupport (πs k)) →
        TendstoUniformly πs π atTop →
          Tendsto (fun k => ∑ j, ∫ x, fderiv ℝ (πs k) x (Pi.single j 1) ∂(μ j)) atTop
            (𝓝 (∫ x, π x ∂ν₁ - ∫ x, π x ∂ν₂))
    := by
  intro n μ ν₁ ν₂ f1 f2 hyp πs π hC hK hU
  have key : ∀ ν : Measure (Fin n → ℝ), IsFiniteMeasure ν →
      Tendsto (fun k => ∫ x, πs k x ∂ν) atTop (𝓝 (∫ x, π x ∂ν)) := by
    intro ν _
    obtain ⟨K, hKb⟩ := (Metric.tendstoUniformly_iff.mp hU 1 one_pos).exists
    obtain ⟨C, hCb⟩ := ((hK K).isCompact_range (hC K).continuous).isBounded.exists_norm_le
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C + 2) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun k => (hC k).continuous.aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.mp hU 1 one_pos] with k hk
      refine Eventually.of_forall fun x => ?_
      have h1 := hk x
      have h2 := hKb x
      have h3 := hCb (πs K x) ⟨x, rfl⟩
      rw [Real.dist_eq] at h1 h2
      rw [Real.norm_eq_abs] at h3
      obtain ⟨a1, a2⟩ := abs_lt.mp h1
      obtain ⟨b1, b2⟩ := abs_lt.mp h2
      obtain ⟨c1, c2⟩ := abs_le.mp h3
      show ‖πs k x‖ ≤ C + 2
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact Eventually.of_forall fun x => hU.tendsto_at x
  have e : (fun k => ∑ j, ∫ x, fderiv ℝ (πs k) x (Pi.single j 1) ∂(μ j)) =
      fun k => ∫ x, πs k x ∂ν₁ - ∫ x, πs k x ∂ν₂ := funext fun k => hyp (πs k) (hC k) (hK k)
  rw [e]
  exact (key ν₁ f1).sub (key ν₂ f2)

end OMA.MO442863

theorem OMA.solution : type_of% @OMA.S_mo_442863.main := by
  exact OMA.MO442863.main'
