import OMAStatements.S_mo_286098
import Mathlib

namespace OMA.MO286098

open OMA.S_mo_286098
open Filter Topology

theorem F_formula (x y : ℝ) : F (x, y) = |x| + |y| + |x - y| + max 0 (max x y) := rfl

theorem F_cont : Continuous F := by
  unfold F
  exact ((continuous_fst.abs.add continuous_snd.abs).add (continuous_fst.sub continuous_snd).abs).add
    (continuous_const.max (continuous_fst.max continuous_snd))

theorem abs_sign (e x : ℝ) (he : e = 1 ∨ e = -1) (h : 0 < e * x) : |x| = e * x := by
  rcases he with rfl | rfl
  · rw [one_mul] at h ⊢
    exact abs_of_pos h
  · rw [neg_one_mul] at h ⊢
    exact abs_of_neg (neg_pos.mp h)

theorem max_sign (e₁ e₂ e₃ x y : ℝ) (h1 : e₁ = 1 ∨ e₁ = -1) (h2 : e₂ = 1 ∨ e₂ = -1)
    (h3 : e₃ = 1 ∨ e₃ = -1) (hx : 0 < e₁ * x) (hy : 0 < e₂ * y) (hxy : 0 < e₃ * (x - y)) :
    4 * max 0 (max x y) = (1 + e₃) * (1 + e₁) * x + (1 - e₃) * (1 + e₂) * y := by
  rcases max_cases x y with ⟨m1, d1⟩ | ⟨m1, d1⟩ <;>
    rcases max_cases 0 (max x y) with ⟨m2, d2⟩ | ⟨m2, d2⟩ <;>
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    linarith

theorem F_sector (e₁ e₂ e₃ : ℝ) (h1 : e₁ = 1 ∨ e₁ = -1) (h2 : e₂ = 1 ∨ e₂ = -1)
    (h3 : e₃ = 1 ∨ e₃ = -1) :
    ∃ A B C : ℝ, ∀ x y : ℝ, 0 < e₁ * x → 0 < e₂ * y → 0 < e₃ * (x - y) →
      F (x, y) = A * x + B * y + C := by
  refine ⟨e₁ + e₃ + (1 + e₃) * (1 + e₁) / 4, e₂ - e₃ + (1 - e₃) * (1 + e₂) / 4, 0,
    fun x y hx hy hxy => ?_⟩
  have hM := max_sign e₁ e₂ e₃ x y h1 h2 h3 hx hy hxy
  rw [F_formula, abs_sign e₁ x h1 hx, abs_sign e₂ y h2 hy, abs_sign e₃ (x - y) h3 hxy]
  linear_combination (1 / 4 : ℝ) * hM

theorem c1 (a a1 a2 : ℝ) (h : a1 + a2 = 2 * a) : 2 * |a| ≤ |a1| + |a2| := by
  calc 2 * |a| = |a1 + a2| := by rw [h, abs_mul, abs_two]
    _ ≤ |a1| + |a2| := abs_add_le _ _

theorem c2 (x y x1 y1 x2 y2 : ℝ) (hx : x1 + x2 = 2 * x) (hy : y1 + y2 = 2 * y) :
    2 * max 0 (max x y) ≤ max 0 (max x1 y1) + max 0 (max x2 y2) := by
  have a1 := le_max_left 0 (max x1 y1)
  have a2 : x1 ≤ max 0 (max x1 y1) := le_trans (le_max_left _ _) (le_max_right _ _)
  have a3 : y1 ≤ max 0 (max x1 y1) := le_trans (le_max_right _ _) (le_max_right _ _)
  have b1 := le_max_left 0 (max x2 y2)
  have b2 : x2 ≤ max 0 (max x2 y2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have b3 : y2 ≤ max 0 (max x2 y2) := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases max_cases x y with ⟨m1, d1⟩ | ⟨m1, d1⟩ <;>
    rcases max_cases 0 (max x y) with ⟨m2, d2⟩ | ⟨m2, d2⟩ <;> linarith

theorem S_bound_x (x y t : ℝ) (h : x = 0 ∨ x = y) :
    2 * |t| ≤ F (x + t, y) + F (x - t, y) - 2 * F (x, y) := by
  rw [F_formula, F_formula, F_formula]
  have k1 := c1 x (x + t) (x - t) (by ring)
  have k3 := c1 (x - y) (x + t - y) (x - t - y) (by ring)
  have k4 := c2 x y (x + t) y (x - t) y (by ring) (by ring)
  rcases h with h | h
  · have e1 : |x + t| = |t| := by rw [h, zero_add]
    have e2 : |x - t| = |t| := by rw [h, zero_sub, abs_neg]
    have e0 : |x| = 0 := by rw [h, abs_zero]
    linarith
  · have e1 : |x + t - y| = |t| := by rw [h, add_sub_cancel_left]
    have e2 : |x - t - y| = |t| := by rw [h, show y - t - y = -t by ring, abs_neg]
    have e0 : |x - y| = 0 := by rw [h, sub_self, abs_zero]
    linarith

theorem S_bound_y (x y t : ℝ) (h : y = 0) :
    2 * |t| ≤ F (x, y + t) + F (x, y - t) - 2 * F (x, y) := by
  rw [F_formula, F_formula, F_formula]
  have k3 := c1 (x - y) (x - (y + t)) (x - (y - t)) (by ring)
  have k4 := c2 x y x (y + t) x (y - t) (by ring) (by ring)
  have e1 : |y + t| = |t| := by rw [h, zero_add]
  have e2 : |y - t| = |t| := by rw [h, zero_sub, abs_neg]
  have e0 : |y| = 0 := by rw [h, abs_zero]
  linarith

theorem not_diff (p d : ℝ × ℝ)
    (hS : ∀ t : ℝ, 2 * |t| ≤ F (p + t • d) + F (p - t • d) - 2 * F p) :
    ¬ DifferentiableAt ℝ F p := by
  intro hF
  have hline : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have hline2 : HasDerivAt (fun t : ℝ => p - t • d) (-d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_sub p
  have hφ : HasDerivAt (fun t : ℝ => F (p + t • d)) (fderiv ℝ F p d) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • d) := by simpa using hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hline
  have hφ2 : HasDerivAt (fun t : ℝ => F (p - t • d)) (fderiv ℝ F p (-d)) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F p) (p - (0 : ℝ) • d) := by simpa using hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hline2
  have hψ : HasDerivAt (fun t : ℝ => F (p + t • d) + F (p - t • d) - 2 * F p) 0 0 :=
    ((hφ.add hφ2).sub_const (2 * F p)).congr_deriv (by rw [map_neg, add_neg_cancel])
  have hlim := hψ.tendsto_slope_zero_right
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), (2 : ℝ) ≤ t⁻¹ • ((F (p + (0 + t) • d) + F (p - (0 + t) • d)
      - 2 * F p) - (F (p + (0 : ℝ) • d) + F (p - (0 : ℝ) • d) - 2 * F p)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h1 := hS t
    rw [abs_of_pos ht'] at h1
    simp only [zero_add, zero_smul, add_zero, sub_zero]
    have e : F p + F p - 2 * F p = 0 := by ring
    rw [e, sub_zero, smul_eq_mul]
    calc (2 : ℝ) = t⁻¹ * (2 * t) := by field_simp
      _ ≤ t⁻¹ * (F (p + t • d) + F (p - t • d) - 2 * F p) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht'.le)
  exact absurd (ge_of_tendsto hlim hge) (by norm_num)

theorem not_diff_line (p : ℝ × ℝ) (h : p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2) :
    ¬ DifferentiableAt ℝ F p := by
  rcases h with h | h | h
  · refine not_diff p (1, 0) (fun t => ?_)
    have e1 : p + t • ((1 : ℝ), (0 : ℝ)) = (p.1 + t, p.2) := by ext <;> simp
    have e2 : p - t • ((1 : ℝ), (0 : ℝ)) = (p.1 - t, p.2) := by ext <;> simp
    rw [e1, e2]
    exact S_bound_x p.1 p.2 t (Or.inl h)
  · refine not_diff p (0, 1) (fun t => ?_)
    have e1 : p + t • ((0 : ℝ), (1 : ℝ)) = (p.1, p.2 + t) := by ext <;> simp
    have e2 : p - t • ((0 : ℝ), (1 : ℝ)) = (p.1, p.2 - t) := by ext <;> simp
    rw [e1, e2]
    exact S_bound_y p.1 p.2 t h
  · refine not_diff p (1, 0) (fun t => ?_)
    have e1 : p + t • ((1 : ℝ), (0 : ℝ)) = (p.1 + t, p.2) := by ext <;> simp
    have e2 : p - t • ((1 : ℝ), (0 : ℝ)) = (p.1 - t, p.2) := by ext <;> simp
    rw [e1, e2]
    exact S_bound_x p.1 p.2 t (Or.inr h)

theorem sup_pair {k : ℕ} (i1 i2 : Fin k) (f : Fin k → ℝ)
    (h : ({i1, i2} : Finset (Fin k)).Nonempty) :
    ({i1, i2} : Finset (Fin k)).sup' h f = max (f i1) (f i2) := by
  simp [Finset.sup'_insert]

theorem sup_triple {k : ℕ} (i1 i2 i3 : Fin k) (f : Fin k → ℝ)
    (h : ({i1, i2, i3} : Finset (Fin k)).Nonempty) :
    ({i1, i2, i3} : Finset (Fin k)).sup' h f = max (f i1) (max (f i2) (f i3)) := by
  simp [Finset.sup'_insert]

theorem rep3 : IsMaxPlusRep 3 F := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 7 → ℝ, a = ![0, 1, -1, 0, 0, 1, -1] := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 7 → ℝ, b = ![0, 0, 0, 1, -1, -1, 1] := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → Finset (Fin 7), S = ![{1, 2}, {3, 4}, {5, 6}, {0, 1, 3}] :=
    ⟨_, rfl⟩
  refine ⟨7, 4, a, b, fun _ => 0, S, fun _ => 1, ?_, fun _ => Or.inl rfl, ?_⟩
  · intro j
    rw [hS]
    fin_cases j <;> decide
  · intro z
    obtain ⟨x, y⟩ := z
    have h0 : S 0 = {1, 2} := by rw [hS]; rfl
    have h1 : S 1 = {3, 4} := by rw [hS]; rfl
    have h2 : S 2 = {5, 6} := by rw [hS]; rfl
    have h3 : S 3 = {0, 1, 3} := by rw [hS]; rfl
    have a0 : a 0 = 0 := by rw [ha]; rfl
    have a1 : a 1 = 1 := by rw [ha]; rfl
    have a2 : a 2 = -1 := by rw [ha]; rfl
    have a3 : a 3 = 0 := by rw [ha]; rfl
    have a4 : a 4 = 0 := by rw [ha]; rfl
    have a5 : a 5 = 1 := by rw [ha]; rfl
    have a6 : a 6 = -1 := by rw [ha]; rfl
    have b0 : b 0 = 0 := by rw [hb]; rfl
    have b1 : b 1 = 0 := by rw [hb]; rfl
    have b2 : b 2 = 0 := by rw [hb]; rfl
    have b3 : b 3 = 1 := by rw [hb]; rfl
    have b4 : b 4 = -1 := by rw [hb]; rfl
    have b5 : b 5 = -1 := by rw [hb]; rfl
    have b6 : b 6 = 1 := by rw [hb]; rfl
    have n0 : ({1, 2} : Finset (Fin 7)).Nonempty := ⟨1, by decide⟩
    have n1 : ({3, 4} : Finset (Fin 7)).Nonempty := ⟨3, by decide⟩
    have n2 : ({5, 6} : Finset (Fin 7)).Nonempty := ⟨5, by decide⟩
    have n3 : ({0, 1, 3} : Finset (Fin 7)).Nonempty := ⟨0, by decide⟩
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    rw [dif_pos n0, dif_pos n1, dif_pos n2, dif_pos n3]
    rw [sup_pair, sup_pair, sup_pair, sup_triple]
    simp only [a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6]
    rw [F_formula]
    simp only [one_mul]
    congr 1
    · congr 1
      · congr 1
        · rw [abs_eq_max_neg]
          congr 1 <;> ring
        · rw [abs_eq_max_neg]
          congr 1 <;> ring
      · rw [abs_eq_max_neg]
        congr 1 <;> ring
    · congr 1
      · ring
      · congr 1 <;> ring

theorem pair_of_card {k : ℕ} (T : Finset (Fin k)) (hne : T.Nonempty) (hc : T.card ≤ 2) :
    ∃ i1 i2 : Fin k, T = {i1, i2} := by
  obtain ⟨i1, hi1⟩ := hne
  by_cases h : T.erase i1 = ∅
  · refine ⟨i1, i1, ?_⟩
    have hT : T = insert i1 (T.erase i1) := (Finset.insert_erase hi1).symm
    rw [hT, h]
    simp
  · obtain ⟨i2, hi2⟩ := Finset.nonempty_iff_ne_empty.mpr h
    refine ⟨i1, i2, ?_⟩
    have hcard : (T.erase i1).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hi1]
      omega
    have hsingle : T.erase i1 = {i2} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi2, fun x hx => Finset.card_le_one.mp hcard x hx i2 hi2⟩
    rw [← hsingle, Finset.insert_erase hi1]

theorem term_bound {k : ℕ} (a b c : Fin k → ℝ) (T : Finset (Fin k)) (hne : T.Nonempty)
    (hc : T.card ≤ 2) :
    ∃ α β M : ℝ, ∀ z : ℝ × ℝ,
      |T.sup' hne (fun i => a i * z.1 + b i * z.2 + c i) -
          T.sup' hne (fun i => a i * (-z).1 + b i * (-z).2 + c i) - (α * z.1 + β * z.2)| ≤ M := by
  obtain ⟨i1, i2, rfl⟩ := pair_of_card T hne hc
  refine ⟨a i1 + a i2, b i1 + b i2, 2 * (|c i1| + |c i2|), fun z => ?_⟩
  rw [sup_pair, sup_pair]
  simp only [Prod.fst_neg, Prod.snd_neg]
  have q1 := le_abs_self (c i1)
  have q2 := neg_abs_le (c i1)
  have q3 := le_abs_self (c i2)
  have q4 := neg_abs_le (c i2)
  rw [abs_le]
  rcases max_cases (a i1 * z.1 + b i1 * z.2 + c i1) (a i2 * z.1 + b i2 * z.2 + c i2) with
    ⟨e1, g1⟩ | ⟨e1, g1⟩ <;>
  rcases max_cases (a i1 * -z.1 + b i1 * -z.2 + c i1) (a i2 * -z.1 + b i2 * -z.2 + c i2) with
    ⟨e2, g2⟩ | ⟨e2, g2⟩ <;>
  constructor <;> linarith

theorem val0 (t : ℝ) (ht : 0 < t) : F (t, t) = 3 * t := by
  rw [F_formula]
  rcases abs_cases ((t : ℝ)) with ⟨ax, bx⟩ | ⟨ax, bx⟩ <;> rcases abs_cases ((t : ℝ)) with ⟨ay, cy⟩ | ⟨ay, cy⟩ <;>
    rcases abs_cases (((t : ℝ)) - ((t : ℝ))) with ⟨axy, cxy⟩ | ⟨axy, cxy⟩ <;>
    rcases max_cases ((t : ℝ)) ((t : ℝ)) with ⟨m1, d1⟩ | ⟨m1, d1⟩ <;>
    rcases max_cases (0 : ℝ) (max ((t : ℝ)) ((t : ℝ))) with ⟨m2, d2⟩ | ⟨m2, d2⟩ <;> linarith

theorem val1 (t : ℝ) (ht : 0 < t) : F (-t, -t) = 2 * t := by
  rw [F_formula]
  rcases abs_cases ((-t : ℝ)) with ⟨ax, bx⟩ | ⟨ax, bx⟩ <;> rcases abs_cases ((-t : ℝ)) with ⟨ay, cy⟩ | ⟨ay, cy⟩ <;>
    rcases abs_cases (((-t : ℝ)) - ((-t : ℝ))) with ⟨axy, cxy⟩ | ⟨axy, cxy⟩ <;>
    rcases max_cases ((-t : ℝ)) ((-t : ℝ)) with ⟨m1, d1⟩ | ⟨m1, d1⟩ <;>
    rcases max_cases (0 : ℝ) (max ((-t : ℝ)) ((-t : ℝ))) with ⟨m2, d2⟩ | ⟨m2, d2⟩ <;> linarith

theorem val2 (t : ℝ) (ht : 0 < t) : F (t, 0) = 3 * t := by
  rw [F_formula]
  rcases abs_cases ((t : ℝ)) with ⟨ax, bx⟩ | ⟨ax, bx⟩ <;> rcases abs_cases ((0 : ℝ)) with ⟨ay, cy⟩ | ⟨ay, cy⟩ <;>
    rcases abs_cases (((t : ℝ)) - ((0 : ℝ))) with ⟨axy, cxy⟩ | ⟨axy, cxy⟩ <;>
    rcases max_cases ((t : ℝ)) ((0 : ℝ)) with ⟨m1, d1⟩ | ⟨m1, d1⟩ <;>
    rcases max_cases (0 : ℝ) (max ((t : ℝ)) ((0 : ℝ))) with ⟨m2, d2⟩ | ⟨m2, d2⟩ <;> linarith

theorem val3 (t : ℝ) (ht : 0 < t) : F (-t, 0) = 2 * t := by
  rw [F_formula]
  rcases abs_cases ((-t : ℝ)) with ⟨ax, bx⟩ | ⟨ax, bx⟩ <;> rcases abs_cases ((0 : ℝ)) with ⟨ay, cy⟩ | ⟨ay, cy⟩ <;>
    rcases abs_cases (((-t : ℝ)) - ((0 : ℝ))) with ⟨axy, cxy⟩ | ⟨axy, cxy⟩ <;>
    rcases max_cases ((-t : ℝ)) ((0 : ℝ)) with ⟨m1, d1⟩ | ⟨m1, d1⟩ <;>
    rcases max_cases (0 : ℝ) (max ((-t : ℝ)) ((0 : ℝ))) with ⟨m2, d2⟩ | ⟨m2, d2⟩ <;> linarith

theorem val4 (t : ℝ) (ht : 0 < t) : F (0, t) = 3 * t := by
  rw [F_formula]
  rcases abs_cases ((0 : ℝ)) with ⟨ax, bx⟩ | ⟨ax, bx⟩ <;> rcases abs_cases ((t : ℝ)) with ⟨ay, cy⟩ | ⟨ay, cy⟩ <;>
    rcases abs_cases (((0 : ℝ)) - ((t : ℝ))) with ⟨axy, cxy⟩ | ⟨axy, cxy⟩ <;>
    rcases max_cases ((0 : ℝ)) ((t : ℝ)) with ⟨m1, d1⟩ | ⟨m1, d1⟩ <;>
    rcases max_cases (0 : ℝ) (max ((0 : ℝ)) ((t : ℝ))) with ⟨m2, d2⟩ | ⟨m2, d2⟩ <;> linarith

theorem val5 (t : ℝ) (ht : 0 < t) : F (0, -t) = 2 * t := by
  rw [F_formula]
  rcases abs_cases ((0 : ℝ)) with ⟨ax, bx⟩ | ⟨ax, bx⟩ <;> rcases abs_cases ((-t : ℝ)) with ⟨ay, cy⟩ | ⟨ay, cy⟩ <;>
    rcases abs_cases (((0 : ℝ)) - ((-t : ℝ))) with ⟨axy, cxy⟩ | ⟨axy, cxy⟩ <;>
    rcases max_cases ((0 : ℝ)) ((-t : ℝ)) with ⟨m1, d1⟩ | ⟨m1, d1⟩ <;>
    rcases max_cases (0 : ℝ) (max ((0 : ℝ)) ((-t : ℝ))) with ⟨m2, d2⟩ | ⟨m2, d2⟩ <;> linarith

theorem no_rep2 : ¬ IsMaxPlusRep 2 F := by
  rintro ⟨k, p, a, b, c, S, s, hS, hs, hrep⟩
  have hterm : ∀ j, ∃ α β M : ℝ, ∀ z : ℝ × ℝ,
      |(S j).sup' (hS j).1 (fun i => a i * z.1 + b i * z.2 + c i) -
          (S j).sup' (hS j).1 (fun i => a i * (-z).1 + b i * (-z).2 + c i) -
            (α * z.1 + β * z.2)| ≤ M :=
    fun j => term_bound a b c (S j) (hS j).1 (hS j).2
  choose α β M hM using hterm
  have hF : ∀ z : ℝ × ℝ,
      F z = ∑ j, s j * (S j).sup' (hS j).1 (fun i => a i * z.1 + b i * z.2 + c i) := by
    intro z
    rw [hrep z]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [dif_pos (hS j).1]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ j, s j * α j := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ j, s j * β j := ⟨_, rfl⟩
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, Mt = ∑ j, M j := ⟨_, rfl⟩
  have hO : ∀ z : ℝ × ℝ, |F z - F (-z) - (P * z.1 + Q * z.2)| ≤ Mt := by
    intro z
    have e : F z - F (-z) - (P * z.1 + Q * z.2) =
        ∑ j, s j * ((S j).sup' (hS j).1 (fun i => a i * z.1 + b i * z.2 + c i) -
          (S j).sup' (hS j).1 (fun i => a i * (-z).1 + b i * (-z).2 + c i) -
            (α j * z.1 + β j * z.2)) := by
      rw [hF z, hF (-z), hP, hQ, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, hMt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    have hsj : |s j| = 1 := by
      rcases hs j with h | h <;> rw [h] <;> simp
    rw [hsj, one_mul]
    exact hM j z
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 3 * |Mt| + 1 := ⟨_, rfl⟩
  have htpos : 0 < t := by
    rw [ht]
    positivity
  have h1 := hO (t, t)
  have h2 := hO (t, 0)
  have h3 := hO (0, t)
  simp only [Prod.neg_mk, neg_zero] at h1 h2 h3
  rw [val0 t htpos, val1 t htpos] at h1
  rw [val2 t htpos, val3 t htpos] at h2
  rw [val4 t htpos, val5 t htpos] at h3
  have q := le_abs_self Mt
  have r1 := (abs_le.mp h1).1
  have r2 := (abs_le.mp h2).2
  have r3 := (abs_le.mp h3).2
  linarith

theorem main' :
    (Continuous F ∧
      (∀ e₁ e₂ e₃ : ℝ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) → (e₃ = 1 ∨ e₃ = -1) →
        ∃ A B C : ℝ, ∀ x y : ℝ, 0 < e₁ * x → 0 < e₂ * y → 0 < e₃ * (x - y) →
          F (x, y) = A * x + B * y + C) ∧
      (∀ p : ℝ × ℝ, p ≠ 0 → (p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2) → ¬ DifferentiableAt ℝ F p)) ∧
    IsMaxPlusRep 3 F ∧ ¬ IsMaxPlusRep 2 F :=
  ⟨⟨F_cont, F_sector, fun p _ h => not_diff_line p h⟩, rep3, no_rep2⟩

end OMA.MO286098

theorem OMA.solution : type_of% @OMA.S_mo_286098.main := by
  exact OMA.MO286098.main'
