import OMAStatements.S_mo_373572
import Mathlib

namespace OMA.MO373572

open OMA.S_mo_373572
open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable def F : ℝ × Circle → ℝ := fun p => ((p.2 : ℂ).re - 2 * p.1) ^ 3

theorem F_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω F := by
  have := finrank_real_complex_fact'
  let c : Circle → ℂ := (↑)
  have hG : ContDiff ℝ ω (fun q : ℝ × ℂ => (q.2.re - 2 * q.1) ^ 3) :=
    ((Complex.reCLM.contDiff.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)).pow 3
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω c := contMDiff_coe_sphere
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) ω
      (fun p : ℝ × Circle => (p.1, c p.2)) :=
    contMDiff_fst.prodMk_space (hc.comp contMDiff_snd)
  exact hG.comp_contMDiff hΦ

theorem comp_eq (t : ℝ) :
    (fun u : ℝ => F (t, Circle.exp u)) = fun u => (Real.cos u - 2 * t) ^ 3 := by
  funext u
  simp [F, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem h1 (t θ : ℝ) : HasDerivAt (fun u : ℝ => (Real.cos u - 2 * t) ^ 3)
    (-3 * (Real.cos θ - 2 * t) ^ 2 * Real.sin θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).sub_const (2 * t)).pow 3
  exact h.congr_deriv (by simp)

theorem d1 (t : ℝ) : deriv (fun u : ℝ => (Real.cos u - 2 * t) ^ 3) =
    fun u => -3 * (Real.cos u - 2 * t) ^ 2 * Real.sin u :=
  funext (fun u => (h1 t u).deriv)

theorem d2 (t θ : ℝ) : deriv (fun u : ℝ => -3 * (Real.cos u - 2 * t) ^ 2 * Real.sin u) θ =
    6 * (Real.cos θ - 2 * t) * Real.sin θ ^ 2 - 3 * (Real.cos θ - 2 * t) ^ 2 * Real.cos θ := by
  have h := ((((Real.hasDerivAt_cos θ).sub_const (2 * t)).pow 2).const_mul (-3)).mul
    (Real.hasDerivAt_sin θ)
  exact (h.congr_deriv (by simp; ring)).deriv

theorem morse_char (t : ℝ) : MorseOnCircle (fun z => F (t, z)) ↔
    ∀ θ : ℝ, -3 * (Real.cos θ - 2 * t) ^ 2 * Real.sin θ = 0 →
      6 * (Real.cos θ - 2 * t) * Real.sin θ ^ 2 - 3 * (Real.cos θ - 2 * t) ^ 2 * Real.cos θ ≠ 0 := by
  unfold MorseOnCircle
  simp only [comp_eq t, d1 t, d2 t]

theorem morse_of (t : ℝ) (ht : ∀ θ : ℝ, Real.cos θ - 2 * t ≠ 0) :
    MorseOnCircle (fun z => F (t, z)) := by
  rw [morse_char]
  intro θ h
  have hc := ht θ
  have hs : Real.sin θ = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exfalso
      rcases mul_eq_zero.mp h' with h'' | h''
      · norm_num at h''
      · exact hc ((pow_eq_zero_iff two_ne_zero).mp h'')
    · exact h'
  have hcos : Real.cos θ ≠ 0 := by
    intro h0
    have h2 := Real.sin_sq_add_cos_sq θ
    rw [hs, h0] at h2
    norm_num at h2
  have hne : (Real.cos θ - 2 * t) ^ 2 * Real.cos θ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hcos
  intro hh
  rw [hs] at hh
  exact hne (by linear_combination (-1 / 3) * hh)

theorem not_morse (t : ℝ) (ht1 : -(1 / 2) ≤ t) (ht2 : t ≤ 1 / 2) :
    ¬ MorseOnCircle (fun z => F (t, z)) := by
  rw [morse_char]
  intro H
  have hcos : Real.cos (Real.arccos (2 * t)) = 2 * t :=
    Real.cos_arccos (by linarith) (by linarith)
  apply H (Real.arccos (2 * t))
  · rw [hcos]; simp
  · rw [hcos]; simp

theorem main' :
    ∃ F : ℝ × Circle → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω F ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∃ x y : Circle, F (t, x) ≠ F (t, y)) ∧
      MorseOnCircle (fun z => F (-1, z)) ∧
      MorseOnCircle (fun z => F (1, z)) ∧
      ¬ ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1),
        MorseOnCircle (fun z => F (t, z)) := by
  refine ⟨F, F_smooth, fun t _ => ⟨Circle.exp 0, Circle.exp Real.pi, ?_⟩, morse_of (-1) ?_,
    morse_of 1 ?_, ?_⟩
  · have e0 := congrFun (comp_eq t) 0
    have e1 := congrFun (comp_eq t) Real.pi
    simp only [Real.cos_zero, Real.cos_pi] at e0 e1
    rw [e0, e1]
    intro h
    have h3 := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective h
    linarith
  · intro θ
    have := Real.neg_one_le_cos θ
    intro h
    linarith
  · intro θ
    have := Real.cos_le_one θ
    intro h
    linarith
  · intro hae
    rw [ae_iff] at hae
    have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ {t | ¬ MorseOnCircle (fun z => F (t, z))} :=
      fun t ht => not_morse t ht.1 ht.2
    have h0 := measure_mono_null hsub hae
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Icc_subset_Icc (by norm_num) (by norm_num)), Real.volume_Icc,
      ENNReal.ofReal_eq_zero] at h0
    norm_num at h0

end OMA.MO373572

theorem OMA.solution : type_of% @OMA.S_mo_373572.main := by
  exact OMA.MO373572.main'
