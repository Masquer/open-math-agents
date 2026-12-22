import OMAStatements.S_mo_309385
import Mathlib

namespace OMA.MO309385

open OMA.S_mo_309385

open OMA.S_mo_309385

open Filter Topology
open OMA.S_mo_309385
theorem main' : 
    (∀ (n : ℕ) (C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (R : (Fin n → ℝ) → Fin n → ℝ) (c : ℝ) (uL uR : Fin n → ℝ)
      (u v w : ℝ → Fin n → ℝ),
      Continuous C → Continuous D → Continuous R →
      SystemFront n C D R c uL uR u v w → R uL = 0 ∧ R uR = 0) ∧
    (∀ (κ d c : ℝ) (f : ℝ → ℝ) (uL uR : ℝ) (U V W : ℝ → ℝ),
      0 < d → Continuous f → uL ≠ uR → Front κ d c f uL uR U V W →
      f uL = 0 ∧ f uR = 0 ∧
      (0 < c + κ ↔ 0 < ∫ s in uL..uR, f s) ∧
      (c + κ = 0 ↔ ∫ s in uL..uR, f s = 0) ∧
      (c + κ < 0 ↔ ∫ s in uL..uR, f s < 0)) ∧
    (∀ a κ : ℝ, ∃ U V W, Front κ 1 (Real.sqrt 2 * (1/2 - a) - κ) (cubic a) 0 1 U V W) ∧
    (∀ a κ : ℝ, (∃ c U V W, 0 < c + κ ∧ Front κ 1 c (cubic a) 0 1 U V W) ↔ a < 1/2)
    := by
  have hLt : ∀ (g g' : ℝ → ℝ) (a : ℝ), (∀ θ, HasDerivAt g (g' θ) θ) → Tendsto g atTop (𝓝 0) →
      Tendsto g' atTop (𝓝 a) → a = 0 := by
    intro g g' a hg hgt hg't
    have hmvt : ∀ θ : ℝ, ∃ ξ : ℝ, θ ≤ ξ ∧ g' ξ = g (θ + 1) - g θ := by
      intro θ
      obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope g g' (lt_add_one θ)
        (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
      refine ⟨ξ, hξ.1.le, ?_⟩
      rw [he, add_sub_cancel_left, div_one]
    choose ξ hξ1 hξ2 using hmvt
    have h2 : Tendsto (fun θ => g' (ξ θ)) atTop (𝓝 a) := hg't.comp (tendsto_atTop_mono hξ1 tendsto_id)
    have h3 : Tendsto (fun θ => g (θ + 1) - g θ) atTop (𝓝 (0 - 0)) :=
      (hgt.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hgt
    rw [show (fun θ => g' (ξ θ)) = fun θ => g (θ + 1) - g θ from funext hξ2] at h2
    have h4 := tendsto_nhds_unique h2 h3
    rw [sub_zero] at h4
    exact h4
  have hLb : ∀ (g g' : ℝ → ℝ) (a : ℝ), (∀ θ, HasDerivAt g (g' θ) θ) → Tendsto g atBot (𝓝 0) →
      Tendsto g' atBot (𝓝 a) → a = 0 := by
    intro g g' a hg hgb hg'b
    have h := hLt (fun θ => g (-θ)) (fun θ => -g' (-θ)) (-a)
      (fun θ => by
        have h1 := (hg (-θ)).comp θ (hasDerivAt_id' θ).neg
        rw [mul_neg_one] at h1
        exact h1)
      (hgb.comp tendsto_neg_atTop_atBot) ((hg'b.comp tendsto_neg_atTop_atBot).neg)
    exact neg_eq_zero.mp h
  have hP1 : ∀ (n : ℕ) (C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (R : (Fin n → ℝ) → Fin n → ℝ) (c : ℝ) (uL uR : Fin n → ℝ) (u v w : ℝ → Fin n → ℝ),
      Continuous C → Continuous D → Continuous R →
      SystemFront n C D R c uL uR u v w → R uL = 0 ∧ R uR = 0 := by
    intro n C D R c uL uR u v w hC hD hR hS
    obtain ⟨_, hDv, heq, hub, hut, hvb, hvt⟩ := hS
    have hmv : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => p.1.mulVec p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have hw : ∀ θ, w θ = -(c • v θ + (C (u θ)).mulVec (v θ) + R (u θ)) := by
      intro θ
      funext j
      have h := congrFun (heq θ) j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h ⊢
      linarith
    have hgen : ∀ (l : Filter ℝ) (uX : Fin n → ℝ), Tendsto u l (𝓝 uX) → Tendsto v l (𝓝 0) →
        Tendsto (fun s => (D (u s)).mulVec (v s)) l (𝓝 0) ∧
        Tendsto w l (𝓝 (-(c • (0 : Fin n → ℝ) + (C uX).mulVec 0 + R uX))) := by
      intro l uX hu hv
      constructor
      · have h : Tendsto (fun s => (D (u s)).mulVec (v s)) l (𝓝 ((D uX).mulVec 0)) :=
          (hmv.tendsto (D uX, 0)).comp (((hD.tendsto uX).comp hu).prodMk_nhds hv)
        rw [Matrix.mulVec_zero] at h
        exact h
      · rw [show w = fun θ => -(c • v θ + (C (u θ)).mulVec (v θ) + R (u θ)) from funext hw]
        exact (((hv.const_smul c).add ((hmv.tendsto (C uX, 0)).comp
          (((hC.tendsto uX).comp hu).prodMk_nhds hv))).add ((hR.tendsto uX).comp hu)).neg
    constructor
    · obtain ⟨hg0, hw0⟩ := hgen atBot uL hub hvb
      funext i
      have h := hLb (fun s => (D (u s)).mulVec (v s) i) (fun θ => w θ i) _
        (fun θ => hasDerivAt_pi.mp (hDv θ) i) (tendsto_pi_nhds.mp hg0 i) (tendsto_pi_nhds.mp hw0 i)
      simpa using h
    · obtain ⟨hg0, hw0⟩ := hgen atTop uR hut hvt
      funext i
      have h := hLt (fun s => (D (u s)).mulVec (v s) i) (fun θ => w θ i) _
        (fun θ => hasDerivAt_pi.mp (hDv θ) i) (tendsto_pi_nhds.mp hg0 i) (tendsto_pi_nhds.mp hw0 i)
      simpa using h
  have hP2 : ∀ (κ d c : ℝ) (f : ℝ → ℝ) (uL uR : ℝ) (U V W : ℝ → ℝ),
      0 < d → Continuous f → uL ≠ uR → Front κ d c f uL uR U V W →
      f uL = 0 ∧ f uR = 0 ∧
      (0 < c + κ ↔ 0 < ∫ s in uL..uR, f s) ∧
      (c + κ = 0 ↔ ∫ s in uL..uR, f s = 0) ∧
      (c + κ < 0 ↔ ∫ s in uL..uR, f s < 0) := by
    intro κ d c f uL uR U V W hd hf hne hF
    obtain ⟨hU, hV, hode, hUb, hUt, hVb, hVt⟩ := hF
    have hW : ∀ θ, W θ = (c * V θ + κ * V θ - f (U θ)) / d := by
      intro θ
      rw [eq_div_iff hd.ne']
      linarith [hode θ]
    have hWl : ∀ (l : Filter ℝ) (x : ℝ), Tendsto U l (𝓝 x) → Tendsto V l (𝓝 0) →
        Tendsto W l (𝓝 ((c * 0 + κ * 0 - f x) / d)) := by
      intro l x hu hv
      rw [show W = fun θ => (c * V θ + κ * V θ - f (U θ)) / d from funext hW]
      exact (((hv.const_mul c).add (hv.const_mul κ)).sub ((hf.tendsto x).comp hu)).div_const d
    have hfz : ∀ x : ℝ, (c * 0 + κ * 0 - f x) / d = 0 → f x = 0 := by
      intro x h
      rcases div_eq_zero_iff.mp h with h1 | h1
      · linarith
      · exact absurd h1 hd.ne'
    have hfL : f uL = 0 := hfz uL (hLb V W _ hV hVb (hWl atBot uL hUb hVb))
    have hfR : f uR = 0 := hfz uR (hLt V W _ hV hVt (hWl atTop uR hUt hVt))
    obtain ⟨Φ, hΦ, hΦL, hΦR⟩ : ∃ Φ : ℝ → ℝ, (∀ x, HasDerivAt Φ (f x) x) ∧ Φ uL = 0 ∧
        Φ uR = ∫ s in uL..uR, f s :=
      ⟨fun x => ∫ s in uL..x, f s, fun x => intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt,
        intervalIntegral.integral_same, rfl⟩
    have hΦc : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (hΦ x).continuousAt
    obtain ⟨H, hH, hHb, hHt⟩ : ∃ H : ℝ → ℝ, (∀ θ, HasDerivAt H ((c + κ) * (V θ * V θ)) θ) ∧
        Tendsto H atBot (𝓝 0) ∧ Tendsto H atTop (𝓝 (∫ s in uL..uR, f s)) := by
      refine ⟨fun θ => d / 2 * (V θ * V θ) + Φ (U θ), fun θ => ?_, ?_, ?_⟩
      · have h3 := (((hV θ).mul (hV θ)).const_mul (d / 2)).add ((hΦ (U θ)).comp θ (hU θ))
        have e : d / 2 * (W θ * V θ + V θ * W θ) + f (U θ) * V θ = (c + κ) * (V θ * V θ) := by
          linear_combination (-(V θ)) * hode θ
        rw [e] at h3
        exact h3
      · have h := ((hVb.mul hVb).const_mul (d / 2)).add ((hΦc.tendsto uL).comp hUb)
        rw [hΦL, mul_zero, mul_zero, add_zero] at h
        exact h
      · have h := ((hVt.mul hVt).const_mul (d / 2)).add ((hΦc.tendsto uR).comp hUt)
        rw [hΦR, mul_zero, mul_zero, zero_add] at h
        exact h
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, V θ₀ ≠ 0 := by
      by_contra hno
      have hz : ∀ θ, V θ = 0 := fun θ => by
        by_contra h
        exact hno ⟨θ, h⟩
      have hconst : ∀ x y, U x = U y := is_const_of_deriv_eq_zero
        (fun x => (hU x).differentiableAt) (fun x => by rw [(hU x).deriv, hz x])
      exact hne ((tendsto_nhds_unique hUb (tendsto_const_nhds.congr fun x => hconst 0 x)).trans
        (tendsto_nhds_unique hUt (tendsto_const_nhds.congr fun x => hconst 0 x)).symm)
    have hkey : ∀ (G : ℝ → ℝ) (k J : ℝ), 0 < k → (∀ θ, HasDerivAt G (k * (V θ * V θ)) θ) →
        Tendsto G atBot (𝓝 0) → Tendsto G atTop (𝓝 J) → 0 < J := by
      intro G k J hk hG hGb hGt
      have hmono : Monotone G := monotone_of_deriv_nonneg (fun x => (hG x).differentiableAt)
        (fun x => by
          rw [(hG x).deriv]
          exact mul_nonneg hk.le (mul_self_nonneg _))
      have hlo : ∀ θ, 0 ≤ G θ := fun θ =>
        le_of_tendsto hGb (eventually_atBot.mpr ⟨θ, fun y hy => hmono hy⟩)
      have hhi : ∀ θ, G θ ≤ J := fun θ =>
        ge_of_tendsto hGt (eventually_atTop.mpr ⟨θ, fun y hy => hmono hy⟩)
      by_contra hJ
      have hz : G = fun _ => 0 := funext fun θ => le_antisymm ((hhi θ).trans (not_lt.mp hJ)) (hlo θ)
      have hd1 : HasDerivAt G 0 θ₀ := by
        rw [hz]
        exact hasDerivAt_const θ₀ 0
      exact absurd ((hG θ₀).unique hd1) (mul_pos hk (mul_self_pos.mpr hθ₀)).ne'
    have hpos : 0 < c + κ → 0 < ∫ s in uL..uR, f s := fun h => hkey H (c + κ) _ h hH hHb hHt
    have hneg : c + κ < 0 → ∫ s in uL..uR, f s < 0 := by
      intro h
      have h1 := hkey (fun θ => -H θ) (-(c + κ)) (-∫ s in uL..uR, f s) (neg_pos.mpr h)
        (fun θ => by
          have h2 := (hH θ).neg
          rw [← neg_mul] at h2
          exact h2)
        (by
          have h2 := hHb.neg
          rw [neg_zero] at h2
          exact h2)
        hHt.neg
      linarith
    have hzero : c + κ = 0 → ∫ s in uL..uR, f s = 0 := by
      intro h
      have hc0 : ∀ x y, H x = H y := is_const_of_deriv_eq_zero
        (fun x => (hH x).differentiableAt) (fun x => by rw [(hH x).deriv, h, zero_mul])
      have e1 := tendsto_nhds_unique hHb (tendsto_const_nhds.congr fun x => hc0 0 x)
      have e2 := tendsto_nhds_unique hHt (tendsto_const_nhds.congr fun x => hc0 0 x)
      rw [e2, ← e1]
    refine ⟨hfL, hfR, ?_⟩
    rcases lt_trichotomy (c + κ) 0 with h | h | h
    · have hI := hneg h
      refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, ⟨fun h' => ?_, fun h' => ?_⟩, ⟨fun _ => hI, fun _ => h⟩⟩ <;>
        linarith
    · have hI := hzero h
      refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, ⟨fun _ => hI, fun _ => h⟩, ⟨fun h' => ?_, fun h' => ?_⟩⟩ <;>
        linarith
    · have hI := hpos h
      refine ⟨⟨fun _ => hI, fun _ => h⟩, ⟨fun h' => ?_, fun h' => ?_⟩, ⟨fun h' => ?_, fun h' => ?_⟩⟩ <;>
        linarith
  have hP3 : ∀ a κ : ℝ, ∃ U V W, Front κ 1 (Real.sqrt 2 * (1 / 2 - a) - κ) (cubic a) 0 1 U V W := by
    intro a κ
    have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨q, hq0, hrq, hqq⟩ : ∃ q : ℝ, 0 < q ∧ Real.sqrt 2 * q = 1 ∧ q * q = 1 / 2 := by
      refine ⟨(Real.sqrt 2)⁻¹, inv_pos.mpr hr0, mul_inv_cancel₀ hr0.ne', ?_⟩
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    obtain ⟨U, hUd⟩ : ∃ U : ℝ → ℝ, U = fun θ => (1 + Real.exp (-θ * q))⁻¹ := ⟨_, rfl⟩
    have hU : ∀ θ, HasDerivAt U (q * (U θ * (1 - U θ))) θ := by
      intro θ
      rw [hUd]
      have hs : (1 + Real.exp (-θ * q)) ≠ 0 := by positivity
      have hi : (1 + Real.exp (-θ * q))⁻¹ * (1 + Real.exp (-θ * q)) = 1 := inv_mul_cancel₀ hs
      have h1 : HasDerivAt (fun y : ℝ => (1 + Real.exp (-y * q))⁻¹)
          (-(Real.exp (-θ * q) * (-1 * q)) / (1 + Real.exp (-θ * q)) ^ 2) θ :=
        ((((hasDerivAt_id' θ).neg.mul_const q).exp).const_add 1).inv hs
      have e : -(Real.exp (-θ * q) * (-1 * q)) / (1 + Real.exp (-θ * q)) ^ 2 =
          q * ((1 + Real.exp (-θ * q))⁻¹ * (1 - (1 + Real.exp (-θ * q))⁻¹)) := by
        rw [div_eq_iff (pow_ne_zero 2 hs)]
        linear_combination (-(q * (1 + Real.exp (-θ * q)) -
          q * ((1 + Real.exp (-θ * q))⁻¹ * (1 + Real.exp (-θ * q)) + 1))) * hi
      rw [e] at h1
      exact h1
    have hUb : Tendsto U atBot (𝓝 0) := by
      rw [hUd]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atBot 1
        (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.atTop_mul_const hq0)))
    have hUt : Tendsto U atTop (𝓝 1) := by
      rw [hUd]
      have h := ((Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_mul_const hq0)).const_add 1).inv₀ (by norm_num)
      simpa using h
    refine ⟨U, fun θ => q * (U θ * (1 - U θ)),
      fun θ => q * (q * (U θ * (1 - U θ)) * (1 - U θ) + U θ * -(q * (U θ * (1 - U θ)))),
      hU, fun θ => ((hU θ).mul ((hU θ).const_sub 1)).const_mul q, fun θ => ?_, hUb, hUt, ?_, ?_⟩
    · simp only [cubic]
      linear_combination ((1 / 2 - a) * (U θ * (1 - U θ))) * hrq -
        (U θ * (1 - U θ) * (1 - 2 * U θ)) * hqq
    · have h := (hUb.mul (hUb.const_sub 1)).const_mul q
      simpa using h
    · have h := (hUt.mul (hUt.const_sub 1)).const_mul q
      simpa using h
  have hP4 : ∀ a κ : ℝ, (∃ c U V W, 0 < c + κ ∧ Front κ 1 c (cubic a) 0 1 U V W) ↔ a < 1 / 2 := by
    intro a κ
    have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hcc : Continuous (cubic a) := by
      show Continuous (fun u : ℝ => u * (1 - u) * (u - a))
      fun_prop
    obtain ⟨U0, V0, W0, hF0⟩ := hP3 a κ
    have h0 := hP2 κ 1 _ (cubic a) 0 1 U0 V0 W0 one_pos hcc zero_ne_one hF0
    constructor
    · rintro ⟨c, U, V, W, hpos, hF⟩
      have h1 := (hP2 κ 1 c (cubic a) 0 1 U V W one_pos hcc zero_ne_one hF).2.2.1.mp hpos
      have h2 := h0.2.2.1.mpr h1
      have h3 : 0 < Real.sqrt 2 * (1 / 2 - a) := by linarith
      have h4 := (mul_pos_iff_of_pos_left hr0).mp h3
      linarith
    · intro ha
      refine ⟨_, U0, V0, W0, ?_, hF0⟩
      have h5 := mul_pos hr0 (sub_pos.mpr ha)
      linarith
  exact ⟨hP1, hP2, hP3, hP4⟩

end OMA.MO309385

theorem OMA.solution : type_of% @OMA.S_mo_309385.main := by
  exact OMA.MO309385.main'
