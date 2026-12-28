import OMAStatements.S_mo_458806_c2
import Mathlib

namespace OMA.MO458806C2

open OMA.S_mo_458806_c2

open OMA.S_mo_458806_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem unb (M : ℝ) : ∃ S : Finset Nat.Primes, M ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
  by_contra h
  exact Nat.Primes.not_summable_one_div
    (summable_of_sum_le (fun p => by positivity)
      (fun S => (not_le.1 (fun hS => h ⟨S, hS⟩)).le))

theorem real_small (t : ℝ) (ht : 0 ≤ t) (h : ∀ M : ℝ, 0 ≤ M → t ≤ Real.exp (-M)) : t = 0 := by
  by_contra hne
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
  have h1 := h (1 / t) (by positivity)
  have h2 : 1 / t + 1 ≤ Real.exp (1 / t) := Real.add_one_le_exp _
  rw [Real.exp_neg] at h1
  have h3 : (Real.exp (1 / t))⁻¹ ≤ (1 / t + 1)⁻¹ := inv_anti₀ (by positivity) h2
  have h4 : (1 / t + 1)⁻¹ < t := by
    rw [inv_lt_comm₀ (by positivity) htpos, inv_eq_one_div]
    linarith
  linarith

theorem null_n (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (p : Nat.Primes) → Ω → Fin p)
    (hm : ∀ p, Measurable (X p))
    (hu : ∀ (p : Nat.Primes) (k : Fin p), μ {ω | X p ω = k} = 1 / (p : ℝ≥0∞))
    (hi : iIndepFun X μ) (n : ℤ) :
    μ {ω | ¬ ∃ p : Nat.Primes, n ∈ coset p (X p ω)} = 0 := by
  have hk : ∀ p : Nat.Primes, ∃ k : Fin p, ∀ x : Fin p, x = k → n ∈ coset p x := by
    intro p
    have hp : (0 : ℤ) < ((p : ℕ) : ℤ) := by exact_mod_cast p.2.pos
    have h1 := Int.emod_nonneg n hp.ne'
    have h2 := Int.emod_lt_of_pos n hp
    refine ⟨⟨(n % ((p : ℕ) : ℤ)).toNat, by omega⟩, ?_⟩
    intro x hx
    subst hx
    refine ⟨n / ((p : ℕ) : ℤ), ?_⟩
    show n = ((p : ℕ) : ℤ) * (n / ((p : ℕ) : ℤ)) + (((n % ((p : ℕ) : ℤ)).toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg h1]
    exact (Int.mul_ediv_add_emod n _).symm
  choose k hk using hk
  have hsub : ∀ S : Finset Nat.Primes,
      {ω | ¬ ∃ p : Nat.Primes, n ∈ coset p (X p ω)} ⊆ ⋂ p ∈ S, (X p) ⁻¹' {k p}ᶜ := by
    intro S ω hω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    intro p _ hp
    exact hω ⟨p, hk p _ hp⟩
  have hprod : ∀ S : Finset Nat.Primes,
      μ (⋂ p ∈ S, (X p) ⁻¹' {k p}ᶜ) = ∏ p ∈ S, μ ((X p) ⁻¹' {k p}ᶜ) :=
    fun S => hi.meas_biInter (fun p _ => ⟨{k p}ᶜ, MeasurableSet.of_discrete, rfl⟩)
  have hone : ∀ p : Nat.Primes, (μ ((X p) ⁻¹' {k p}ᶜ)).toReal = 1 - 1 / (p : ℝ) := by
    intro p
    have hms : MeasurableSet ((X p) ⁻¹' {k p}) := hm p (MeasurableSet.singleton _)
    have hc : (X p) ⁻¹' {k p}ᶜ = ((X p) ⁻¹' {k p})ᶜ := rfl
    have h2 : μ ((X p) ⁻¹' {k p}) = 1 / (p : ℝ≥0∞) := hu p (k p)
    have h3 : 1 / (p : ℝ≥0∞) ≤ 1 := h2 ▸ prob_le_one
    rw [hc, prob_compl_eq_one_sub hms, h2, ENNReal.toReal_sub_of_le h3 ENNReal.one_ne_top]
    simp
  have hbound : ∀ M : ℝ, 0 ≤ M →
      (μ {ω | ¬ ∃ p : Nat.Primes, n ∈ coset p (X p ω)}).toReal ≤ Real.exp (-M) := by
    intro M _
    obtain ⟨S, hS⟩ := unb M
    calc (μ {ω | ¬ ∃ p : Nat.Primes, n ∈ coset p (X p ω)}).toReal
        ≤ (μ (⋂ p ∈ S, (X p) ⁻¹' {k p}ᶜ)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hsub S))
      _ = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
          rw [hprod S, ENNReal.toReal_prod]
          exact Finset.prod_congr rfl (fun p _ => hone p)
      _ ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) := by
          apply Finset.prod_le_prod
          · intro p _
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.one_lt.le
            have hp2 : 1 / (p : ℝ) ≤ 1 := by
              rw [div_le_one (by linarith)]
              exact hp1
            linarith
          · intro p _
            have hp3 := Real.add_one_le_exp (-(1 / (p : ℝ)))
            linarith
      _ = Real.exp (-∑ p ∈ S, (1 / (p : ℝ))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (-M) := Real.exp_le_exp.2 (by linarith)
  have hz := real_small _ ENNReal.toReal_nonneg hbound
  rcases (ENNReal.toReal_eq_zero_iff _).1 hz with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

theorem main' : 
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (p : Nat.Primes) → Ω → Fin p),
    (∀ p, Measurable (X p)) →
    (∀ (p : Nat.Primes) (k : Fin p), μ {ω | X p ω = k} = 1 / (p : ℝ≥0∞)) →
    iIndepFun X μ →
    ∫⁻ ω, (missed (fun p => X p ω) : ℝ≥0∞) ∂μ = 0
    := by
  intro Ω _ μ _ X hm hu hi
  have hae : ∀ᵐ ω ∂μ, ∀ n : ℤ, ∃ p : Nat.Primes, n ∈ coset p (X p ω) := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    exact null_n Ω μ X hm hu hi n
  have hz : (fun ω => ((missed (fun p => X p ω) : ℕ∞) : ℝ≥0∞)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hae] with ω hω
    have hempty : (⋃ p : Nat.Primes, coset p (X p ω))ᶜ = ∅ := by
      rw [Set.compl_empty_iff]
      exact Set.eq_univ_of_forall (fun n => Set.mem_iUnion.2 (hω n))
    have e : missed (fun p => X p ω) = 0 := by
      unfold missed
      rw [Set.encard_eq_zero]
      exact hempty
    show ((missed (fun p => X p ω) : ℕ∞) : ℝ≥0∞) = 0
    rw [e]
    simp
  rw [lintegral_congr_ae hz, lintegral_zero]

end OMA.MO458806C2

theorem OMA.solution : type_of% @OMA.S_mo_458806_c2.main := by
  exact OMA.MO458806C2.main'
