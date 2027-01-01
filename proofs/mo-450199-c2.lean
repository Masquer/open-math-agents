import OMAStatements.S_mo_450199_c2
import Mathlib

namespace Pf450199
open OMA.S_mo_450199_c2

/-- The Laplacian of `w_A` is the constant `-A`. -/
private lemma lap_w (A ν s₁ s₂ s t : ℝ) : lap (w A ν s₁ s₂) s t = -A := by
  have h1 : (deriv fun x => w A ν s₁ s₂ x t) = fun x => -A * (x - s₁ - (s₂ - s₁) / 2) := by
    funext x
    have h0 : HasDerivAt (fun x : ℝ => x - s₁ - (s₂ - s₁) / 2) 1 x :=
      ((hasDerivAt_id x).sub_const _).sub_const _
    have h := (((h0.pow 2).const_sub (((s₂ - s₁) / 2) ^ 2)).const_mul (1 / 2 * A)).add_const ν
    refine (h.congr_deriv ?_).deriv
    norm_num; ring
  have h2 : deriv (fun x => -A * (x - s₁ - (s₂ - s₁) / 2)) s = -A := by
    have h0 : HasDerivAt (fun x : ℝ => x - s₁ - (s₂ - s₁) / 2) 1 s :=
      ((hasDerivAt_id s).sub_const _).sub_const _
    simpa using (h0.const_mul (-A)).deriv
  have h3 : (fun y => w A ν s₁ s₂ s y) = fun _ => w A ν s₁ s₂ s 0 := rfl
  unfold lap
  rw [h1, h2, h3]
  simp

/-- The sharp criterion for `(-Δ - μ) w_A ≥ μ` on the whole interval. -/
private lemma crit {μ ν s₁ s₂ : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν) (hs : s₁ < s₂) (A : ℝ) :
    (∀ s ∈ Set.Icc s₁ s₂, ∀ t : ℝ, μ ≤ -lap (w A ν s₁ s₂) s t - μ * w A ν s₁ s₂ s t) ↔
      0 < A ∧ 2 * μ * (1 + ν) ≤ A * (2 - μ * ((s₂ - s₁) / 2) ^ 2) := by
  simp only [lap_w, w]
  constructor
  · intro h
    have ha := h s₁ ⟨le_rfl, hs.le⟩ 0
    have hm := h (s₁ + (s₂ - s₁) / 2) ⟨by linarith, by linarith⟩ 0
    have hμν : 0 ≤ μ * ν := mul_nonneg hμ.le hν
    ring_nf at ha hm ⊢
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hA, h⟩ s _ _
    have : 0 ≤ μ * A * (s - s₁ - (s₂ - s₁) / 2) ^ 2 := by positivity
    nlinarith

end Pf450199

open OMA.S_mo_450199_c2 Pf450199 in
theorem OMA.solution : type_of% @OMA.S_mo_450199_c2.main := by
  intro μ ν s₁ s₂ hμ hν hs
  refine ⟨?_, crit hμ hν hs, ?_⟩
  · intro s hsI t
    have hc : 0 < μ * (μ * (1 + ν)) := by positivity
    have key : -lap (v μ ν s₁ s₂) s t - μ * v μ ν s₁ s₂ s t
        = μ - 1 / 2 * (μ * (μ * (1 + ν))) * ((s - s₁) * (s₂ - s)) := by
      unfold v
      rw [lap_w]
      unfold w
      ring
    have hp : 0 ≤ (s - s₁) * (s₂ - s) :=
      mul_nonneg (sub_nonneg.2 hsI.1) (sub_nonneg.2 hsI.2)
    rw [key]
    refine ⟨by nlinarith [mul_nonneg hc.le hp], ?_⟩
    constructor
    · intro h
      have h0 : (μ * (μ * (1 + ν))) * ((s - s₁) * (s₂ - s)) = 0 := by linarith
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hc.ne') with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> ring
  · constructor
    · rintro ⟨A, hA⟩
      obtain ⟨h1, h2⟩ := (crit hμ hν hs A).1 hA
      have h3 : 0 < A * (2 - μ * ((s₂ - s₁) / 2) ^ 2) := lt_of_lt_of_le (by positivity) h2
      have := (mul_pos_iff_of_pos_left h1).1 h3
      linarith
    · intro h
      have hd : 0 < 2 - μ * ((s₂ - s₁) / 2) ^ 2 := by linarith
      refine ⟨2 * μ * (1 + ν) / (2 - μ * ((s₂ - s₁) / 2) ^ 2), (crit hμ hν hs _).2 ⟨by positivity, ?_⟩⟩
      rw [div_mul_cancel₀ _ hd.ne']
