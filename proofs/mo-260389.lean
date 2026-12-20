import OMAStatements.S_mo_260389
import Mathlib

namespace OMA.MO260389

open OMA.S_mo_260389

open OMA.S_mo_260389

theorem main' : 
    (∀ q : Space, q ∈ Set.range cover ↔ q.1 * q.2.1 = q.2.2 ^ 2) ∧
    (∀ p q : Plane, cover p = cover q ↔ p = q ∨ p = -q) ∧
    (∀ p : Plane, p ≠ 0 → ∀ ξ, conormal p ξ → disc ξ = 0) ∧ disc dc ≠ 0 ∧
    ∃ (r : Plane → ℂ) (s : ℂ → Plane) (H : ℝ × Plane → Plane) (J : ℝ × ℂ → ℂ),
      Continuous r ∧ Continuous s ∧ Continuous H ∧ Continuous J ∧
      (∀ z, inside (s z) ∧ r (s z) = z ∧ s (-z) = -s z) ∧
      (∀ p, r (-p) = -r p ∧ H (0,p) = p ∧ H (1,p) = s (r p)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p, inside p →
        inside (H (t,p)) ∧ H (t,-p) = -H (t,p) ∧ r (H (t,p)) = r p ∧
        size p ≤ Complex.normSq (r p) ∧ Complex.normSq (r p) ≤ 2 * size (H (t,p))) ∧
      (∀ z, J (0,z) = z ∧ J (1,z) = -z ∧ ∀ t, ‖J (t,z)‖ = ‖z‖)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    constructor
    · rintro ⟨p, hp⟩
      have h1 : p.1 ^ 2 = x := congrArg Prod.fst hp
      have h2 : p.2 ^ 2 = y := congrArg (fun s : OMA.S_mo_260389.Space => s.2.1) hp
      have h3 : p.1 * p.2 = z := congrArg (fun s : OMA.S_mo_260389.Space => s.2.2) hp
      show x * y = z ^ 2
      rw [← h1, ← h2, ← h3]
      ring
    · intro h
      have h0 : x * y = z ^ 2 := h
      by_cases hx : x = 0
      · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq y (by norm_num : 0 < 2)
        have hz : z = 0 := by
          rw [hx, zero_mul] at h0
          exact (pow_eq_zero_iff two_ne_zero).mp h0.symm
        refine ⟨(0, b), ?_⟩
        show ((((0 : ℂ)) ^ 2, b ^ 2, (0 : ℂ) * b) : OMA.S_mo_260389.Space) = (x, y, z)
        simp [hx, hz, hb]
      · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 2)
        have ha0 : a ≠ 0 := by
          intro ha1
          apply hx
          rw [← ha, ha1]
          norm_num
        have e2 : (z / a) ^ 2 = y := by
          rw [div_pow, ha, ← h0]
          exact mul_div_cancel_left₀ y hx
        have e3 : a * (z / a) = z := by field_simp
        refine ⟨(a, z / a), ?_⟩
        show ((a ^ 2, (z / a) ^ 2, a * (z / a)) : OMA.S_mo_260389.Space) = (x, y, z)
        rw [ha, e2, e3]
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩
    constructor
    · intro h
      have h1 : p1 ^ 2 = q1 ^ 2 := congrArg Prod.fst h
      have h2 : p2 ^ 2 = q2 ^ 2 := congrArg (fun s : OMA.S_mo_260389.Space => s.2.1) h
      have h3 : p1 * p2 = q1 * q2 := congrArg (fun s : OMA.S_mo_260389.Space => s.2.2) h
      have k1 : (p1 - q1) * (p1 + q1) = 0 := by linear_combination h1
      have k2 : (p2 - q2) * (p2 + q2) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp k1 with a1 | a1
      · rcases mul_eq_zero.mp k2 with a2 | a2
        · exact Or.inl (Prod.ext (sub_eq_zero.mp a1) (sub_eq_zero.mp a2))
        · have k3 : q1 * q2 = 0 := by linear_combination (-1/2 : ℂ) * h3 + (1/2 : ℂ) * p2 * a1 + (1/2 : ℂ) * q1 * a2
          rcases mul_eq_zero.mp k3 with b | b
          · refine Or.inr (Prod.ext ?_ ?_)
            · show p1 = -q1
              linear_combination a1 + 2 * b
            · show p2 = -q2
              linear_combination a2
          · refine Or.inl (Prod.ext (sub_eq_zero.mp a1) ?_)
            show p2 = q2
            linear_combination a2 - 2 * b
      · rcases mul_eq_zero.mp k2 with a2 | a2
        · have k3 : q1 * q2 = 0 := by linear_combination (-1/2 : ℂ) * h3 + (1/2 : ℂ) * p2 * a1 - (1/2 : ℂ) * q1 * a2
          rcases mul_eq_zero.mp k3 with b | b
          · refine Or.inl (Prod.ext ?_ (sub_eq_zero.mp a2))
            show p1 = q1
            linear_combination a1 - 2 * b
          · refine Or.inr (Prod.ext ?_ ?_)
            · show p1 = -q1
              linear_combination a1
            · show p2 = -q2
              linear_combination a2 + 2 * b
        · refine Or.inr (Prod.ext ?_ ?_)
          · show p1 = -q1
            linear_combination a1
          · show p2 = -q2
            linear_combination a2
    · rintro (h | h)
      · rw [h]
      · rw [h]
        show (((-q1) ^ 2, (-q2) ^ 2, (-q1) * (-q2)) : OMA.S_mo_260389.Space) = (q1 ^ 2, q2 ^ 2, q1 * q2)
        rw [neg_sq, neg_sq, neg_mul_neg]
  · rintro ⟨p1, p2⟩ hp ⟨a, b, c⟩ ⟨h1, h2⟩
    have h1b : 2 * a * p1 + c * p2 = 0 := h1
    have h2b : 2 * b * p2 + c * p1 = 0 := h2
    show 4 * a * b - c ^ 2 = 0
    have k1 : (4 * a * b - c ^ 2) * p1 = 0 := by linear_combination 2 * b * h1b - c * h2b
    have k2 : (4 * a * b - c ^ 2) * p2 = 0 := by linear_combination 2 * a * h2b - c * h1b
    rcases mul_eq_zero.mp k1 with k | k
    · exact k
    · rcases mul_eq_zero.mp k2 with k3 | k3
      · exact k3
      · exact (hp (Prod.ext k k3)).elim
  · show (4 * (0 : ℂ) * 0 - 1 ^ 2) ≠ 0
    norm_num
  · have hcont : ∀ κ : ℂ → ℂ, Continuous κ → Continuous (fun p : OMA.S_mo_260389.Plane => p.1 - κ p.2) ∧ Continuous (fun q : ℝ × OMA.S_mo_260389.Plane => ((q.2.1 - (q.1 : ℂ) * κ q.2.2, ((1 - q.1 : ℝ) : ℂ) * q.2.2) : OMA.S_mo_260389.Plane)) := by
      intro κ hκ
      exact ⟨by fun_prop, by fun_prop⟩
    obtain ⟨hr, hH⟩ := hcont (starRingEnd ℂ) Complex.continuous_conj
    refine ⟨fun p => p.1 - (starRingEnd ℂ) p.2, fun z => (z, 0), fun q => (q.2.1 - (q.1 : ℂ) * (starRingEnd ℂ) q.2.2, ((1 - q.1 : ℝ) : ℂ) * q.2.2), fun q => Complex.exp (((Real.pi * q.1 : ℝ) : ℂ) * Complex.I) * q.2, hr, by fun_prop, hH, by fun_prop, ?_, ?_, ?_, ?_⟩
    · intro z
      refine ⟨?_, ?_, ?_⟩
      · show (z * 0).re ≤ 0
        simp
      · show z - (starRingEnd ℂ) 0 = z
        simp
      · show ((-z, 0) : OMA.S_mo_260389.Plane) = -(z, 0)
        simp
    · intro p
      refine ⟨?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
      · show -p.1 - (starRingEnd ℂ) (-p.2) = -(p.1 - (starRingEnd ℂ) p.2)
        rw [map_neg]
        ring
      · show p.1 - ((0 : ℝ) : ℂ) * (starRingEnd ℂ) p.2 = p.1
        simp
      · show ((1 - 0 : ℝ) : ℂ) * p.2 = p.2
        simp
      · show p.1 - ((1 : ℝ) : ℂ) * (starRingEnd ℂ) p.2 = p.1 - (starRingEnd ℂ) p.2
        simp
      · show ((1 - 1 : ℝ) : ℂ) * p.2 = 0
        simp
    · rintro t ⟨ht0, ht1⟩ p hin
      have hA : p.1.re * p.2.re - p.1.im * p.2.im ≤ 0 := by
        rw [← Complex.mul_re]
        exact hin
      refine ⟨?_, Prod.ext ?_ ?_, ?_, ?_, ?_⟩
      · show ((p.1 - (t : ℂ) * (starRingEnd ℂ) p.2) * (((1 - t : ℝ) : ℂ) * p.2)).re ≤ 0
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (neg_nonneg.mpr hA), mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ht0) (add_nonneg (sq_nonneg p.2.re) (sq_nonneg p.2.im))]
      · show -p.1 - (t : ℂ) * (starRingEnd ℂ) (-p.2) = -(p.1 - (t : ℂ) * (starRingEnd ℂ) p.2)
        rw [map_neg]
        ring
      · show ((1 - t : ℝ) : ℂ) * (-p.2) = -(((1 - t : ℝ) : ℂ) * p.2)
        ring
      · show (p.1 - (t : ℂ) * (starRingEnd ℂ) p.2) - (starRingEnd ℂ) (((1 - t : ℝ) : ℂ) * p.2) = p.1 - (starRingEnd ℂ) p.2
        rw [map_mul, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      · show Complex.normSq p.1 + Complex.normSq p.2 ≤ Complex.normSq (p.1 - (starRingEnd ℂ) p.2)
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        nlinarith [hA]
      · show Complex.normSq (p.1 - (starRingEnd ℂ) p.2) ≤ 2 * (Complex.normSq (p.1 - (t : ℂ) * (starRingEnd ℂ) p.2) + Complex.normSq (((1 - t : ℝ) : ℂ) * p.2))
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg (p.1.re - t * p.2.re + (1 - t) * p.2.re), sq_nonneg (p.1.im + t * p.2.im - (1 - t) * p.2.im)]
    · intro z
      refine ⟨?_, ?_, fun t => ?_⟩
      · show Complex.exp (((Real.pi * 0 : ℝ) : ℂ) * Complex.I) * z = z
        rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
      · show Complex.exp (((Real.pi * 1 : ℝ) : ℂ) * Complex.I) * z = -z
        rw [mul_one, Complex.exp_pi_mul_I]
        ring
      · show ‖Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) * z‖ = ‖z‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end OMA.MO260389

theorem OMA.solution : type_of% @OMA.S_mo_260389.main := by
  exact OMA.MO260389.main'
