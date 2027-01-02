import OMAStatements.S_arxiv_2105_02686_c2
import Mathlib

namespace MajU

open Filter Topology OMA.S_arxiv_2105_02686_c2

lemma seg_deriv (p : ℂ) (s : ℝ) : HasDerivAt (seg p) (p - 1) s := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have h2 := (h.mul_const (p - 1)).const_add 1
  rw [one_mul] at h2
  exact h2

lemma seg_lim (p : ℂ) : Tendsto (seg p) (𝓝[<] 1) (𝓝 p) := by
  have h := (seg_deriv p 1).continuousAt.tendsto
  have e : seg p 1 = p := by simp [seg]
  rw [e] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma seg_sub (p : ℂ) (s : ℝ) : seg p s - p = ((s - 1 : ℝ) : ℂ) * (p - 1) := by
  simp [seg]; ring

lemma ev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT one_pos

lemma comp_deriv {u : ℂ → ℂ} {p : ℂ} {s : ℝ} (h : SolvesAt u (seg p s)) :
    HasDerivAt (fun s => u (seg p s))
      (8 * (seg p s * u (seg p s) ^ 2 - 1) / (1 - seg p s ^ 2 * u (seg p s)) * (p - 1)) s := by
  exact h.2.comp s (seg_deriv p s)

lemma no_blow (u : ℂ → ℂ) (p : ℂ) (hp : p ≠ 0)
    (H : ∀ s ∈ Set.Ioo (0 : ℝ) 1, SolvesAt u (seg p s)) :
    ¬ Tendsto (fun s => ‖u (seg p s)‖) (𝓝[<] 1) atTop := by
  intro hT
  have hy : Tendsto (fun s => (u (seg p s))⁻¹) (𝓝[<] 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hT.inv_tendsto_atTop.congr fun s => ?_
    simp
  set k : ℝ → ℂ := fun s => -(8 * (p - 1)) * (seg p s - (u (seg p s))⁻¹ ^ 2) /
    ((u (seg p s))⁻¹ - seg p s ^ 2) with hk
  have hkl : Tendsto k (𝓝[<] 1) (𝓝 (-(8 * (p - 1)) * (p - 0 ^ 2) / (0 - p ^ 2))) := by
    refine Tendsto.div ?_ ?_ (by simpa using hp)
    · exact ((seg_lim p).sub (hy.pow 2)).const_mul _
    · exact hy.sub ((seg_lim p).pow 2)
  set K : ℝ := ‖-(8 * (p - 1)) * (p - 0 ^ 2) / (0 - p ^ 2)‖ + 1 with hK
  have hkb : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖k s‖ < K :=
    hkl.norm.eventually (gt_mem_nhds (by rw [hK]; linarith))
  have hu : ∀ᶠ s in 𝓝[<] (1 : ℝ), 1 ≤ ‖u (seg p s)‖ := hT.eventually_ge_atTop 1
  have all := (ev.and (hkb.and hu))
  obtain ⟨l, hl, hls⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 all
  simp only [Set.mem_Iio] at hl
  set g : ℝ → ℝ := fun s => ‖(u (seg p s))⁻¹‖ ^ 2 * Real.exp (2 * K * s) with hg
  have hgd : ∀ s ∈ Set.Ioo l 1, ∃ d, 0 ≤ d ∧ HasDerivAt g d s := by
    intro s hs
    obtain ⟨h01, hks, hus⟩ := hls hs
    have hne : u (seg p s) ≠ 0 := by
      intro h; rw [h] at hus; norm_num at hus
    have h1 := (comp_deriv (H s h01)).inv hne
    have hden := (H s h01).1
    have hden2 : (u (seg p s))⁻¹ - seg p s ^ 2 ≠ 0 := by
      intro h
      apply hden
      have := congrArg (· * u (seg p s)) h
      simpa [sub_mul, hne] using this
    have h2 : HasDerivAt (fun s => (u (seg p s))⁻¹) (k s * (u (seg p s))⁻¹) s := by
      have e : k s * (u (seg p s))⁻¹ = -(8 * (seg p s * u (seg p s) ^ 2 - 1) /
          (1 - seg p s ^ 2 * u (seg p s)) * (p - 1)) / u (seg p s) ^ 2 := by
        have e0 : (u (seg p s))⁻¹ - seg p s ^ 2 = (1 - seg p s ^ 2 * u (seg p s)) / u (seg p s) := by
          field_simp
        simp only [hk, e0]
        generalize u (seg p s) = U at *
        generalize seg p s = z at *
        field_simp
      rw [e]; exact h1
    have h3 := h2.norm_sq
    have h4 : HasDerivAt (fun s : ℝ => Real.exp (2 * K * s)) (Real.exp (2 * K * s) * (2 * K)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * K)).exp
    refine ⟨_, ?_, h3.mul h4⟩
    have h5 := abs_real_inner_le_norm (u (seg p s))⁻¹ (k s * (u (seg p s))⁻¹)
    rw [norm_mul] at h5
    have h6 := (abs_le.1 h5).1
    have h7 : ‖k s‖ * ‖(u (seg p s))⁻¹‖ ^ 2 ≤ K * ‖(u (seg p s))⁻¹‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hks.le (by positivity)
    have h8 := Real.exp_pos (2 * K * s)
    have h9 : 0 ≤ 2 * inner ℝ (u (seg p s))⁻¹ (k s * (u (seg p s))⁻¹) +
        2 * K * ‖(u (seg p s))⁻¹‖ ^ 2 := by nlinarith
    nlinarith [mul_nonneg h9 h8.le]
  have hmono : MonotoneOn g (Set.Ioo l 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo l 1) ?_ ?_ ?_
    · intro s hs; obtain ⟨d, _, hd⟩ := hgd s hs; exact hd.continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Ioo] at hs; obtain ⟨d, _, hd⟩ := hgd s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Ioo] at hs; obtain ⟨d, h0, hd⟩ := hgd s hs
      rw [hd.deriv]; exact h0
  have hg0 : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (2 * K * s)) (𝓝[<] 1) (𝓝 (Real.exp (2 * K * 1))) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    have h2 := (hy.norm.pow 2).mul h1
    rwa [norm_zero, zero_pow two_ne_zero, zero_mul] at h2
  have hm : (l + 1) / 2 ∈ Set.Ioo l 1 := ⟨by linarith, by linarith⟩
  have hpos : 0 < g ((l + 1) / 2) := by
    obtain ⟨_, _, hus⟩ := hls hm
    have : u (seg p ((l + 1) / 2)) ≠ 0 := by
      intro h; rw [h] at hus; norm_num at hus
    have : 0 < ‖(u (seg p ((l + 1) / 2)))⁻¹‖ := norm_pos_iff.2 (inv_ne_zero this)
    positivity
  have : g ((l + 1) / 2) ≤ 0 := by
    refine ge_of_tendsto hg0 ?_
    filter_upwards [Ioo_mem_nhdsLT hm.2] with s hs
    exact hmono hm ⟨hm.1.trans hs.1, hs.2⟩ hs.1.le
  linarith

lemma regular (u : ℂ → ℂ) (p : ℂ)
    (H : ∀ s ∈ Set.Ioo (0 : ℝ) 1, SolvesAt u (seg p s)) (a : ℂ)
    (ha : Tendsto (fun s => u (seg p s)) (𝓝[<] 1) (𝓝 a)) (h : p ^ 2 * a ≠ 1) :
    ∃ b : ℂ, Tendsto (fun s => deriv u (seg p s)) (𝓝[<] 1) (𝓝 b) := by
  refine ⟨8 * (p * a ^ 2 - 1) / (1 - p ^ 2 * a), ?_⟩
  have h1 : Tendsto (fun s => 8 * (seg p s * u (seg p s) ^ 2 - 1) / (1 - seg p s ^ 2 * u (seg p s)))
      (𝓝[<] 1) (𝓝 (8 * (p * a ^ 2 - 1) / (1 - p ^ 2 * a))) := by
    refine Tendsto.div ?_ ?_ (sub_ne_zero.2 (Ne.symm h))
    · exact ((((seg_lim p).mul (ha.pow 2)).sub_const 1).const_mul 8)
    · exact ((((seg_lim p).pow 2).mul ha).const_sub 1)
  refine h1.congr' ?_
  filter_upwards [ev] with s hs
  exact ((H s hs).2.deriv).symm

lemma root (u : ℂ → ℂ) (p : ℂ) (hp : p ≠ 0) (hp3 : p ^ 3 ≠ 1)
    (H : ∀ s ∈ Set.Ioo (0 : ℝ) 1, SolvesAt u (seg p s)) (a : ℂ)
    (ha : Tendsto (fun s => u (seg p s)) (𝓝[<] 1) (𝓝 a)) (h : p ^ 2 * a = 1) :
    Tendsto (fun s => (u (seg p s) - a) ^ 2 / (seg p s - p)) (𝓝[<] 1)
          (𝓝 (16 * (p ^ 3 - 1) / p ^ 5)) := by
  have hc : p - 1 ≠ 0 := by
    intro h0; apply hp3; rw [sub_eq_zero.1 h0]; norm_num
  set D : ℝ → ℂ := fun s => 1 - seg p s ^ 2 * u (seg p s) with hD
  have hDl : Tendsto D (𝓝[<] 1) (𝓝 0) := by
    have := (((seg_lim p).pow 2).mul ha).const_sub 1
    rwa [h, sub_self] at this
  set G : ℝ → ℂ := fun s => 2 * (p - 1) * (-(2 * seg p s * u (seg p s) * D s)
    - 8 * seg p s ^ 2 * (seg p s * u (seg p s) ^ 2 - 1)) with hG
  set L : ℂ := 2 * (p - 1) * (-(2 * p * a * 0) - 8 * p ^ 2 * (p * a ^ 2 - 1)) with hL
  have hGl : Tendsto G (𝓝[<] 1) (𝓝 L) := by
    have h1 := (((seg_lim p).const_mul 2).mul ha).mul hDl
    have h2 := (((seg_lim p).pow 2).const_mul 8).mul (((seg_lim p).mul (ha.pow 2)).sub_const 1)
    exact (h1.neg.sub h2).const_mul (2 * (p - 1))
  have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => D s ^ 2) (G s) s := by
    intro s hs
    have h1 := comp_deriv (H s hs)
    have h2 := (((seg_deriv p s).pow 2).mul h1).const_sub 1
    have h3 := h2.pow 2
    have hden := (H s hs).1
    refine h3.congr_deriv ?_
    simp only [hG, hD, Pi.mul_apply, Pi.pow_apply]
    generalize u (seg p s) = U at *
    generalize seg p s = z at *
    push_cast
    field_simp
    ring
  set E : ℝ → ℂ := fun s => if s < 1 then D s ^ 2 else 0 with hE
  have hEd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt E (G s) s := by
    intro s hs
    refine (hd s hs).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs.2] with x hx
    simp only [hE]; rw [if_pos (show x < 1 from hx)]
  have hE1 : E 1 = 0 := by simp [hE]
  have hEl : Tendsto E (𝓝[<] 1) (𝓝 0) := by
    have h1 := hDl.pow 2
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [hE]; rw [if_pos (show x < 1 from hx)]
  have hder : HasDerivWithinAt E L (Set.Iic 1) 1 := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Set.Ioo 0 1) ?_ ?_ ?_ ?_
    · intro s hs; exact (hEd s hs).differentiableAt.differentiableWithinAt
    · rw [ContinuousWithinAt, hE1]
      exact hEl.mono_left (nhdsWithin_mono _ fun x hx => hx.2)
    · exact Ioo_mem_nhdsLT one_pos
    · refine hGl.congr' ?_
      filter_upwards [ev] with s hs
      exact (hEd s hs).deriv.symm
  have hq : Tendsto (fun s : ℝ => D s ^ 2 / (seg p s - p)) (𝓝[<] 1) (𝓝 (L / (p - 1))) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 hder)
    have h2 : Set.Iic (1 : ℝ) \ {1} = Set.Iio 1 := by ext; simp [lt_iff_le_and_ne]
    rw [h2] at h1
    refine (h1.div_const (p - 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s < 1 := hs
    have : ((s : ℂ) - 1) ≠ 0 := by
      intro h0; have : (s : ℂ) = ((1 : ℝ) : ℂ) := by simpa using sub_eq_zero.1 h0
      exact hs'.ne (Complex.ofReal_injective this)
    rw [slope_def_module, hE1, seg_sub]
    simp only [hE, if_pos hs', sub_zero, Complex.real_smul]
    push_cast
    field_simp
  -- pass from D to u - a
  have hform : ∀ᶠ s in 𝓝[<] (1 : ℝ), (D s ^ 2 / (seg p s - p) + 2 * D s * a * (seg p s + p) +
      a ^ 2 * (seg p s + p) ^ 2 * (seg p s - p)) / seg p s ^ 4 =
      (u (seg p s) - a) ^ 2 / (seg p s - p) := by
    have hz : ∀ᶠ s in 𝓝[<] (1 : ℝ), seg p s ≠ 0 := (seg_lim p).eventually_ne hp
    filter_upwards [hz, self_mem_nhdsWithin] with s hz hs
    have hs' : s < 1 := hs
    have h1 : seg p s - p ≠ 0 := by
      rw [seg_sub]
      refine mul_ne_zero ?_ hc
      exact_mod_cast (sub_neg.2 hs').ne
    have h2 : D s = -(seg p s ^ 2 * (u (seg p s) - a)) - a * (seg p s + p) * (seg p s - p) := by
      simp only [hD]; linear_combination -h
    rw [h2]
    field_simp
    ring
  have hlim := ((hq.add (((hDl.const_mul 2).mul_const a).mul ((seg_lim p).add_const p))).add
    ((((seg_lim p).add_const p).pow 2).const_mul (a ^ 2) |>.mul ((seg_lim p).sub_const p))).div
    ((seg_lim p).pow 4) (pow_ne_zero 4 hp)
  have hlim2 := hlim.congr' hform
  convert hlim2 using 2
  have ea : a = 1 / p ^ 2 := by field_simp; linear_combination h
  rw [hL, ea]
  field_simp
  ring

end MajU

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686_c2.main := by
  intro u p hp hp3 H
  refine ⟨MajU.no_blow u p hp H, fun a ha => ⟨MajU.regular u p H a ha, fun h =>
    ⟨MajU.root u p hp hp3 H a ha h, ?_⟩⟩⟩
  exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 hp3)) (pow_ne_zero 5 hp)
