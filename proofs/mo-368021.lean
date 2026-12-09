import OMAStatements.S_mo_368021
import Mathlib

open OMA.S_mo_368021 in
theorem OMA.solution : type_of% @OMA.S_mo_368021.main := by
  intro U hU hconn b k g M hb hk hg S E I R hflow h0 hS0 hE0 hI0 hR0
  have hg0 : g ≠ 0 := hg.ne'
  have dS : ∀ z ∈ U, HasDerivAt S (-b * S z * I z) z := fun z hz => (hflow z hz).1
  have dE : ∀ z ∈ U, HasDerivAt E (b * S z * I z - k * E z) z := fun z hz => (hflow z hz).2.1
  have dI : ∀ z ∈ U, HasDerivAt I (k * E z - g * I z) z := fun z hz => (hflow z hz).2.2.1
  have dR : ∀ z ∈ U, HasDerivAt R (g * I z) z := fun z hz => (hflow z hz).2.2.2
  have hconst : ∀ F : ℝ → ℝ, (∀ z ∈ U, HasDerivAt F 0 z) → ∀ z ∈ U, F z = F 0 := by
    intro F hF z hz
    exact IsOpen.is_const_of_deriv_eq_zero hU hconn
      (fun y hy => (hF y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hF y hy).deriv) hz h0
  have hsum : ∀ z ∈ U, S z + E z + I z + R z = M := by
    intro z hz
    have hF : ∀ y ∈ U, HasDerivAt (fun y => S y + E y + I y + R y) 0 y := by
      intro y hy
      have h : HasDerivAt (fun y => S y + E y + I y + R y)
          (-b * S y * I y + (b * S y * I y - k * E y) + (k * E y - g * I y) + g * I y) y :=
        (((dS y hy).add (dE y hy)).add (dI y hy)).add (dR y hy)
      convert h using 1
      ring
    have h : S z + E z + I z + R z = S 0 + E 0 + I 0 + R 0 := hconst _ hF z hz
    rw [hS0, hE0, hI0, hR0] at h
    linarith
  have hSexp : ∀ z ∈ U, S z * Real.exp (b / g * R z) = M - 1 := by
    intro z hz
    have hF : ∀ y ∈ U, HasDerivAt (fun y => S y * Real.exp (b / g * R y)) 0 y := by
      intro y hy
      have h : HasDerivAt (fun y => S y * Real.exp (b / g * R y))
          (-b * S y * I y * Real.exp (b / g * R y)
            + S y * (Real.exp (b / g * R y) * (b / g * (g * I y)))) y :=
        (dS y hy).mul (((dR y hy).const_mul (b / g)).exp)
      have e : b / g * (g * I y) = b * I y := by
        rw [div_mul_eq_mul_div, div_eq_iff hg0]
        ring
      convert h using 1
      rw [e]
      ring
    have h : S z * Real.exp (b / g * R z) = S 0 * Real.exp (b / g * R 0) := hconst _ hF z hz
    rw [h, hS0, hR0, mul_zero, Real.exp_zero, mul_one]
  have eR : ∀ z ∈ U, deriv R =ᶠ[nhds z] fun y => g * I y := by
    intro z hz
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (dR y hy).deriv
  -- the derivatives of I, written with J = I' and A = b S I
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, ∀ z, J z = k * E z - g * I z := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, ∀ z, A z = b * S z * I z := ⟨_, fun _ => rfl⟩
  have dS' : ∀ z ∈ U, HasDerivAt S (-(A z)) z := by
    intro z hz
    have h := dS z hz
    rw [hA]
    convert h using 1
    ring
  have dI' : ∀ z ∈ U, HasDerivAt I (J z) z := by
    intro z hz
    rw [hJ]
    exact dI z hz
  obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ → ℝ, ∀ z, G2 z = k * A z - (k + g) * J z - k * g * I z :=
    ⟨_, fun _ => rfl⟩
  have dJ : ∀ z ∈ U, HasDerivAt J (G2 z) z := by
    intro z hz
    have h : HasDerivAt (fun y => k * E y - g * I y)
        (k * (b * S z * I z - k * E z) - g * (k * E z - g * I z)) z :=
      ((dE z hz).const_mul k).sub ((dI z hz).const_mul g)
    have e : J = fun y => k * E y - g * I y := funext hJ
    rw [e]
    convert h using 1
    rw [hG2, hA, hJ]
    ring
  obtain ⟨GA, hGA⟩ : ∃ GA : ℝ → ℝ, ∀ z, GA z = -b * A z * I z + b * S z * J z := ⟨_, fun _ => rfl⟩
  have dA : ∀ z ∈ U, HasDerivAt A (GA z) z := by
    intro z hz
    have h : HasDerivAt (fun y => b * S y * I y) (b * (-(A z)) * I z + b * S z * J z) z :=
      ((dS' z hz).const_mul b).mul (dI' z hz)
    have e : A = fun y => b * S y * I y := funext hA
    rw [e]
    convert h using 1
    rw [hGA]
    ring
  obtain ⟨G3, hG3⟩ : ∃ G3 : ℝ → ℝ, ∀ z, G3 z = k * GA z - (k + g) * G2 z - k * g * J z :=
    ⟨_, fun _ => rfl⟩
  have dG2 : ∀ z ∈ U, HasDerivAt G2 (G3 z) z := by
    intro z hz
    have h : HasDerivAt (fun y => k * A y - (k + g) * J y - k * g * I y)
        (k * GA z - (k + g) * G2 z - k * g * J z) z :=
      (((dA z hz).const_mul k).sub ((dJ z hz).const_mul (k + g))).sub ((dI' z hz).const_mul (k * g))
    have e : G2 = fun y => k * A y - (k + g) * J y - k * g * I y := funext hG2
    rw [e, hG3]
    exact h
  obtain ⟨GA2, hGA2⟩ : ∃ GA2 : ℝ → ℝ, ∀ z, GA2 z =
      -b * (GA z * I z + A z * J z) + b * (-(A z) * J z + S z * G2 z) := ⟨_, fun _ => rfl⟩
  have dGA : ∀ z ∈ U, HasDerivAt GA (GA2 z) z := by
    intro z hz
    have h : HasDerivAt (fun y => -b * A y * I y + b * S y * J y)
        ((-b * GA z * I z + -b * A z * J z) + (b * (-(A z)) * J z + b * S z * G2 z)) z :=
      (((dA z hz).const_mul (-b)).mul (dI' z hz)).add (((dS' z hz).const_mul b).mul (dJ z hz))
    have e : GA = fun y => -b * A y * I y + b * S y * J y := funext hGA
    rw [e]
    convert h using 1
    rw [hGA2]
    ring
  obtain ⟨G4, hG4⟩ : ∃ G4 : ℝ → ℝ, ∀ z, G4 z = k * GA2 z - (k + g) * G3 z - k * g * G2 z :=
    ⟨_, fun _ => rfl⟩
  have dG3 : ∀ z ∈ U, HasDerivAt G3 (G4 z) z := by
    intro z hz
    have h : HasDerivAt (fun y => k * GA y - (k + g) * G2 y - k * g * J y)
        (k * GA2 z - (k + g) * G3 z - k * g * G2 z) z :=
      (((dGA z hz).const_mul k).sub ((dG2 z hz).const_mul (k + g))).sub ((dJ z hz).const_mul (k * g))
    have e : G3 = fun y => k * GA y - (k + g) * G2 y - k * g * J y := funext hG3
    rw [e, hG4]
    exact h
  obtain ⟨GA3, hGA3⟩ : ∃ GA3 : ℝ → ℝ, ∀ z, GA3 z =
      -b * ((GA2 z * I z + GA z * J z) + (GA z * J z + A z * G2 z))
        + b * ((-(GA z) * J z + -(A z) * G2 z) + (-(A z) * G2 z + S z * G3 z)) := ⟨_, fun _ => rfl⟩
  have dGA2 : ∀ z ∈ U, HasDerivAt GA2 (GA3 z) z := by
    intro z hz
    have h : HasDerivAt (fun y => -b * (GA y * I y + A y * J y) + b * (-(A y) * J y + S y * G2 y))
        (-b * ((GA2 z * I z + GA z * J z) + (GA z * J z + A z * G2 z))
          + b * ((-(GA z) * J z + -(A z) * G2 z) + (-(A z) * G2 z + S z * G3 z))) z :=
      ((((dGA z hz).mul (dI' z hz)).add ((dA z hz).mul (dJ z hz))).const_mul (-b)).add
        (((((dA z hz).neg).mul (dJ z hz)).add ((dS' z hz).mul (dG2 z hz))).const_mul b)
    have e : GA2 = fun y => -b * (GA y * I y + A y * J y) + b * (-(A y) * J y + S y * G2 y) :=
      funext hGA2
    rw [e, hGA3]
    exact h
  obtain ⟨G5, hG5⟩ : ∃ G5 : ℝ → ℝ, ∀ z, G5 z = k * GA3 z - (k + g) * G4 z - k * g * G3 z :=
    ⟨_, fun _ => rfl⟩
  have dG4 : ∀ z ∈ U, HasDerivAt G4 (G5 z) z := by
    intro z hz
    have h : HasDerivAt (fun y => k * GA2 y - (k + g) * G3 y - k * g * G2 y)
        (k * GA3 z - (k + g) * G4 z - k * g * G3 z) z :=
      (((dGA2 z hz).const_mul k).sub ((dG3 z hz).const_mul (k + g))).sub ((dG2 z hz).const_mul (k * g))
    have e : G4 = fun y => k * GA2 y - (k + g) * G3 y - k * g * G2 y := funext hG4
    rw [e, hG5]
    exact h
  have step : ∀ (F G H : ℝ → ℝ) (t : ℝ), t ∈ U → F =ᶠ[nhds t] G →
      (∀ z ∈ U, HasDerivAt G (H z) z) → deriv F =ᶠ[nhds t] H := by
    intro F G H t ht hFG hG
    refine hFG.deriv.trans ?_
    filter_upwards [hU.mem_nhds ht] with z hz
    exact (hG z hz).deriv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [(dR 0 h0).deriv, hI0, mul_one]
  · intro z hz
    have hS : S z = (M - 1) * Real.exp (-(b / g) * R z) := by
      have h := hSexp z hz
      have hne : Real.exp (b / g * R z) ≠ 0 := (Real.exp_pos _).ne'
      have e : Real.exp (-(b / g) * R z) = (Real.exp (b / g * R z))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [e, ← h]
      exact (mul_inv_cancel_right₀ hne (S z)).symm
    have hR1 : deriv R z = g * I z := (dR z hz).deriv
    have hR2 : deriv (deriv R) z = g * (k * E z - g * I z) := by
      rw [(eR z hz).deriv_eq]
      exact ((dI z hz).const_mul g).deriv
    refine ⟨hS, ?_, ?_, ?_⟩
    · rw [hR2, hR1, ← hS]
      linear_combination (k * g) * hsum z hz
    · rw [hR1, mul_div_cancel_left₀ _ hg0]
    · rw [hR2, (dI z hz).deriv]
      constructor
      · intro h
        rw [h, mul_zero]
      · intro h
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hg0
        · exact h'
  · intro t ht hSt hIt hdI hbs
    have e1 : deriv I =ᶠ[nhds t] J := step I I J t ht Filter.EventuallyEq.rfl dI'
    have e2 : deriv (deriv I) =ᶠ[nhds t] G2 := step _ _ _ t ht e1 dJ
    have e3 : deriv (deriv (deriv I)) =ᶠ[nhds t] G3 := step _ _ _ t ht e2 dG2
    have e4 : deriv (deriv (deriv (deriv I))) =ᶠ[nhds t] G4 := step _ _ _ t ht e3 dG3
    have e5 : deriv (deriv (deriv (deriv (deriv I)))) =ᶠ[nhds t] G5 := step _ _ _ t ht e4 dG4
    have hJt : J t = 0 := by
      rw [← e1.eq_of_nhds]
      exact hdI
    have hG2t : G2 t = curvature b k g (S t) (I t) := by
      rw [hG2, hJt, hA]
      simp only [curvature]
      ring
    have hG3t : G3 t = cubic b k g (S t) (I t) := by
      rw [hG3, hGA, hG2t, hJt, hA]
      simp only [cubic]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e2.eq_of_nhds]
      exact hG2t
    · rw [e3.eq_of_nhds]
      exact hG3t
    · intro h3zero
      rw [e5.eq_of_nhds]
      have hG3z : G3 t = 0 := by
        rw [← e3.eq_of_nhds]
        exact h3zero
      have hq : (k + g) * (g - b * S t) = b ^ 2 * S t * I t := by
        have h := hG3t
        rw [hG3z] at h
        simp only [cubic, curvature] at h
        have hki : k * I t ≠ 0 := (mul_pos hk hIt).ne'
        have h' : k * I t * ((k + g) * (g - b * S t) - b ^ 2 * S t * I t) = 0 := by
          linear_combination (-1 : ℝ) * h
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' hki
        · linarith
      have hw : 0 < g - b * S t := by linarith
      have hbi : 0 < b * I t := mul_pos hb hIt
      have h1 : (k + g) * (3 * k * (g - b * S t))
          < (k + g) * (b ^ 2 * I t ^ 2 + (k + g) * (b * I t)) := by
        have e1' : (k + g) * (3 * k * (g - b * S t)) = 3 * k * (b * S t) * (b * I t) := by
          linear_combination 3 * k * hq
        rw [e1']
        have e2' : 3 * k * (b * S t) * (b * I t) < 3 * k * g * (b * I t) := by
          have h3k : 0 < 3 * k * (b * I t) := by positivity
          nlinarith [mul_lt_mul_of_pos_left hbs h3k]
        have e3' : 3 * k * g * (b * I t) ≤ (k + g) ^ 2 * (b * I t) := by
          have h' : 3 * k * g ≤ (k + g) ^ 2 := by nlinarith [sq_nonneg (k - g), mul_pos hk hg]
          exact mul_le_mul_of_nonneg_right h' hbi.le
        have e4' : (k + g) ^ 2 * (b * I t) ≤ (k + g) * (b ^ 2 * I t ^ 2 + (k + g) * (b * I t)) := by
          have h' : 0 ≤ (k + g) * (b ^ 2 * I t ^ 2) := by positivity
          nlinarith
        linarith
      have h2 : 3 * k * (g - b * S t) < b ^ 2 * I t ^ 2 + (k + g) * (b * I t) :=
        lt_of_mul_lt_mul_left h1 (by positivity)
      have hT : G5 t = (k + g) * (g - b * S t) * (k * I t)
          * (-(b ^ 2 * I t ^ 2) + 3 * k * (g - b * S t) - (k + g) * (b * I t)) := by
        simp only [hG5, hGA3, hG4, hGA2, hG3z, hGA, hG2, hJt, hA]
        linear_combination (-(-k * b ^ 2 * (I t) ^ 3 + 4 * k ^ 2 * (I t) * (g - b * S t)
          - (k + g) * k * b * (I t) ^ 2)) * hq
      rw [hT]
      have hpos : 0 < (k + g) * (g - b * S t) * (k * I t) :=
        mul_pos (mul_pos (by linarith) hw) (mul_pos hk hIt)
      exact mul_neg_of_pos_of_neg hpos (by linarith)
    · rw [← hG2t, Asymptotics.isLittleO_iff]
      intro ε hε
      have hlo := hasDerivAt_iff_isLittleO.mp (dJ t ht)
      rw [Asymptotics.isLittleO_iff] at hlo
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((hlo hε).and (hU.mem_nhds ht))
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
      intro z hz
      have hderiv : ∀ y ∈ Metric.closedBall t (dist z t),
          HasDerivWithinAt (fun y => I y - (I t + G2 t / 2 * (y - t) ^ 2)) (J y - G2 t * (y - t))
            (Metric.closedBall t (dist z t)) y := by
        intro y hy
        have hyU : y ∈ U := (hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hz)).2
        have h3 : HasDerivAt (fun y : ℝ => (y - t) ^ 2) (2 * (y - t)) y := by
          have h4 : HasDerivAt (fun y : ℝ => (y - t) ^ 2) (((2 : ℕ) : ℝ) * (y - t) ^ (2 - 1) * 1) y :=
            ((hasDerivAt_id' y).sub_const t).pow 2
          convert h4 using 1
          norm_num
        have h2 : HasDerivAt (fun y : ℝ => I t + G2 t / 2 * (y - t) ^ 2) (G2 t * (y - t)) y := by
          have h5 : HasDerivAt (fun y : ℝ => I t + G2 t / 2 * (y - t) ^ 2) (G2 t / 2 * (2 * (y - t))) y :=
            (h3.const_mul (G2 t / 2)).const_add (I t)
          convert h5 using 1
          ring
        have h6 : HasDerivAt (fun y => I y - (I t + G2 t / 2 * (y - t) ^ 2))
            (J y - G2 t * (y - t)) y := (dI' y hyU).sub h2
        exact h6.hasDerivWithinAt
      have hbound : ∀ y ∈ Metric.closedBall t (dist z t),
          ‖J y - G2 t * (y - t)‖ ≤ ε * dist z t := by
        intro y hy
        have hy' := Metric.mem_closedBall.mp hy
        have h1 := (hball (lt_of_le_of_lt hy' hz)).1
        have h2 : J y - G2 t * (y - t) = J y - J t - (y - t) • G2 t := by
          rw [hJt, smul_eq_mul]
          ring
        rw [h2]
        refine h1.trans ?_
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left hy' hε.le
      have hmv : ‖(I z - (I t + G2 t / 2 * (z - t) ^ 2)) - (I t - (I t + G2 t / 2 * (t - t) ^ 2))‖
          ≤ ε * dist z t * ‖z - t‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
          (convex_closedBall t (dist z t)) (Metric.mem_closedBall_self dist_nonneg)
          (Metric.mem_closedBall.mpr le_rfl)
      have e0 : I t - (I t + G2 t / 2 * (t - t) ^ 2) = 0 := by ring
      rw [e0, sub_zero, dist_eq_norm] at hmv
      rw [norm_pow]
      calc ‖I z - (I t + G2 t / 2 * (z - t) ^ 2)‖ ≤ ε * ‖z - t‖ * ‖z - t‖ := hmv
        _ = ε * ‖z - t‖ ^ 2 := by ring
