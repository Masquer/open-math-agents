import OMAStatements.S_mo_308792
import Mathlib

namespace OMA.MO308792

noncomputable def gR (a0 b0 c0 d0 y : ℝ) : ℝ := c0 * y ^ 2 + (d0 - a0) * y - b0

noncomputable def hR (q1 q2 n2 t1 y : ℝ) : ℝ := (q2 * y - q1) * (t1 * y - n2)

theorem big (g h : ℝ) (hh : h ≠ 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℝ, R < N → (0 < h → 0 < g + N * h) ∧ (h < 0 → g + N * h < 0) := by
  refine ⟨|g| / |h|, by positivity, fun N hN => ?_⟩
  have hpos : 0 < |h| := abs_pos.mpr hh
  have h1 : |g| < N * |h| := by rwa [div_lt_iff₀ hpos] at hN
  constructor
  · intro h0
    rw [abs_of_pos h0] at h1
    linarith [neg_abs_le g]
  · intro h0
    rw [abs_of_neg h0] at h1
    linarith [le_abs_self g]

theorem key (q1 q2 n2 t1 : ℤ) (hq2 : 0 < q2) (ht1 : 0 < t1)
    (hcop1 : IsCoprime q1 q2) (hcop2 : IsCoprime n2 t1) (δ : ℝ) (hδ : 0 < δ)
    (hgap : 2 * δ < (q1 : ℝ) / q2 - (n2 : ℝ) / t1) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ 2 < |a + d| ∧
      ∃ p q : ℝ, |p - (n2 : ℝ) / t1| ≤ δ ∧ |q - (q1 : ℝ) / q2| ≤ δ ∧
        (c : ℝ) * p ^ 2 + ((d : ℝ) - a) * p - b = 0 ∧
        (c : ℝ) * q ^ 2 + ((d : ℝ) - a) * q - b = 0 := by
  obtain ⟨u, v, huv⟩ := hcop1
  obtain ⟨u', v', huv'⟩ := hcop2
  have hQ2 : (0 : ℝ) < q2 := by exact_mod_cast hq2
  have hT1 : (0 : ℝ) < t1 := by exact_mod_cast ht1
  have hQ2' : (q2 : ℝ) ≠ 0 := ne_of_gt hQ2
  have hT1' : (t1 : ℝ) ≠ 0 := ne_of_gt hT1
  have hK : (0 : ℝ) < (q2 : ℝ) * t1 := mul_pos hQ2 hT1
  have hm : (1 : ℤ) ≤ q1 * t1 - q2 * n2 := by
    have h1 : (n2 : ℝ) / t1 < (q1 : ℝ) / q2 := by linarith
    rw [div_lt_div_iff₀ hT1 hQ2] at h1
    have h2 : n2 * q2 < q1 * t1 := by exact_mod_cast h1
    linarith
  have hfac : ∀ y : ℝ, hR q1 q2 n2 t1 y =
      (q2 : ℝ) * t1 * ((y - (q1 : ℝ) / q2) * (y - (n2 : ℝ) / t1)) := by
    intro y
    unfold hR
    field_simp
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℝ, x1 = (q1 : ℝ) / q2 := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℝ, x2 = (n2 : ℝ) / t1 := ⟨_, rfl⟩
  rw [← hx1, ← hx2] at hgap
  simp only [← hx1, ← hx2] at hfac
  rw [← hx1, ← hx2]
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℤ, a0 = -q1 * u' - v * t1 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℤ, b0 = -q1 * v' + v * n2 := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℤ, c0 = -q2 * u' + u * t1 := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℤ, d0 = -q2 * v' - u * n2 := ⟨_, rfl⟩
  have hpos1 : 0 < hR q1 q2 n2 t1 (x2 - δ) := by
    rw [hfac]
    exact mul_pos hK (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  have hneg2 : hR q1 q2 n2 t1 (x2 + δ) < 0 := by
    rw [hfac]
    exact mul_neg_of_pos_of_neg hK (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  have hneg3 : hR q1 q2 n2 t1 (x1 - δ) < 0 := by
    rw [hfac]
    exact mul_neg_of_pos_of_neg hK (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  have hpos4 : 0 < hR q1 q2 n2 t1 (x1 + δ) := by
    rw [hfac]
    exact mul_pos hK (mul_pos (by linarith) (by linarith))
  obtain ⟨R1, hR1, B1⟩ := big (gR a0 b0 c0 d0 (x2 - δ)) _ (ne_of_gt hpos1)
  obtain ⟨R2, hR2, B2⟩ := big (gR a0 b0 c0 d0 (x2 + δ)) _ (ne_of_lt hneg2)
  obtain ⟨R3, hR3, B3⟩ := big (gR a0 b0 c0 d0 (x1 - δ)) _ (ne_of_lt hneg3)
  obtain ⟨R4, hR4, B4⟩ := big (gR a0 b0 c0 d0 (x1 + δ)) _ (ne_of_gt hpos4)
  obtain ⟨N, hN⟩ := exists_nat_gt (R1 + R2 + R3 + R4 + |((a0 + d0 : ℤ) : ℝ)| + 3)
  have habs := abs_nonneg ((a0 + d0 : ℤ) : ℝ)
  have hF : ∀ y : ℝ, ((c0 + N * (q2 * t1) : ℤ) : ℝ) * y ^ 2 +
      (((d0 - N * (q2 * n2) : ℤ) : ℝ) - ((a0 + N * (q1 * t1) : ℤ) : ℝ)) * y -
        ((b0 - N * (q1 * n2) : ℤ) : ℝ) =
      gR a0 b0 c0 d0 y + (N : ℝ) * hR q1 q2 n2 t1 y := by
    intro y
    unfold gR hR
    push_cast
    ring
  have hcont : Continuous (fun y : ℝ => gR a0 b0 c0 d0 y + (N : ℝ) * hR q1 q2 n2 t1 y) := by
    unfold gR hR
    fun_prop
  refine ⟨a0 + N * (q1 * t1), b0 - N * (q1 * n2), c0 + N * (q2 * t1), d0 - N * (q2 * n2),
    ?_, ?_, ?_⟩
  · rw [ha0, hb0, hc0, hd0]
    linear_combination (u' * n2 + v' * t1) * huv + huv'
  · have h1 : (3 : ℝ) - (N : ℝ) < ((a0 + d0 : ℤ) : ℝ) := by
      linarith [neg_abs_le ((a0 + d0 : ℤ) : ℝ)]
    have h2 : (3 : ℤ) - (N : ℤ) < a0 + d0 := by exact_mod_cast h1
    have h3 : (N : ℤ) * 1 ≤ (N : ℤ) * (q1 * t1 - q2 * n2) :=
      mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg N)
    have h4 : 2 < a0 + N * (q1 * t1) + (d0 - N * (q2 * n2)) := by linarith
    exact lt_of_lt_of_le h4 (le_abs_self _)
  · have f1 := (B1 N (by linarith)).1 hpos1
    have f2 := (B2 N (by linarith)).2 hneg2
    have f3 := (B3 N (by linarith)).2 hneg3
    have f4 := (B4 N (by linarith)).1 hpos4
    obtain ⟨p, hpI, hp0⟩ := intermediate_value_Icc' (show x2 - δ ≤ x2 + δ by linarith)
      hcont.continuousOn ⟨le_of_lt f2, le_of_lt f1⟩
    obtain ⟨q, hqI, hq0⟩ := intermediate_value_Icc (show x1 - δ ≤ x1 + δ by linarith)
      hcont.continuousOn ⟨le_of_lt f3, le_of_lt f4⟩
    refine ⟨p, q, abs_le.mpr ⟨by linarith [hpI.1], by linarith [hpI.2]⟩,
      abs_le.mpr ⟨by linarith [hqI.1], by linarith [hqI.2]⟩, ?_, ?_⟩
    · exact (hF p).trans hp0
    · exact (hF q).trans hq0

theorem main' : ∀ z0 : ℂ, 0 < z0.im → ∀ ε : ℝ, 0 < ε →
      ∃ a b c d : ℤ, a * d - b * c = 1 ∧ 2 < |a + d| ∧
        ∃ p q : ℝ, p ≠ q ∧ (c : ℝ) * p ^ 2 + ((d : ℝ) - a) * p - b = 0 ∧
          (c : ℝ) * q ^ 2 + ((d : ℝ) - a) * q - b = 0 ∧
          ∃ z : ℂ, 0 < z.im ∧ dist z z0 < ε ∧
            (z.re - (p + q) / 2) ^ 2 + z.im ^ 2 = ((p - q) / 2) ^ 2 := by
  intro z0 hz ε hε
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 8 ∧ δ ≤ z0.im / 4 :=
    ⟨min (ε / 8) (z0.im / 4), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨r1, hr1a, hr1b⟩ :=
    exists_rat_btwn (show z0.re + z0.im < z0.re + z0.im + δ by linarith)
  obtain ⟨r2, hr2a, hr2b⟩ :=
    exists_rat_btwn (show z0.re - z0.im < z0.re - z0.im + δ by linarith)
  have e1 : ((r1.num : ℤ) : ℝ) / (((r1.den : ℕ) : ℤ) : ℝ) = (r1 : ℝ) := by
    rw [Rat.cast_def, Int.cast_natCast]
  have e2 : ((r2.num : ℤ) : ℝ) / (((r2.den : ℕ) : ℤ) : ℝ) = (r2 : ℝ) := by
    rw [Rat.cast_def, Int.cast_natCast]
  obtain ⟨a, b, c, d, hdet, htr, p, q, hp, hq, hfp, hfq⟩ :=
    key r1.num r1.den r2.num r2.den (by exact_mod_cast r1.den_pos)
      (by exact_mod_cast r2.den_pos) (Rat.isCoprime_num_den r1) (Rat.isCoprime_num_den r2)
      δ hδ (by rw [e1, e2]; linarith)
  rw [e1] at hq
  rw [e2] at hp
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  obtain ⟨hq1, hq2⟩ := abs_le.mp hq
  refine ⟨a, b, c, d, hdet, htr, p, q, ne_of_lt (by linarith), hfp, hfq,
    Complex.mk ((p + q) / 2) ((q - p) / 2), ?_, ?_, ?_⟩
  · show 0 < (q - p) / 2
    linarith
  · rw [Complex.dist_eq]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have hre : |(p + q) / 2 - z0.re| < 2 * δ := by
      rw [abs_lt]; constructor <;> linarith
    have him : |(q - p) / 2 - z0.im| < 2 * δ := by
      rw [abs_lt]; constructor <;> linarith
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  · show ((p + q) / 2 - (p + q) / 2) ^ 2 + ((q - p) / 2) ^ 2 = ((p - q) / 2) ^ 2
    ring

end OMA.MO308792

theorem OMA.solution : type_of% @OMA.S_mo_308792.main := by
  exact OMA.MO308792.main'
