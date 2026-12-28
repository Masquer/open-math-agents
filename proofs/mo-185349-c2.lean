import OMAStatements.S_mo_185349_c2
import Mathlib

namespace OMA.MO185349C2

open OMA.S_mo_185349_c2

open OMA.S_mo_185349_c2

open MvPolynomial

noncomputable def Fq : MvPolynomial (Fin 3) ℚ :=
  (X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 - X 2 ^ 2) * (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) + X 2 ^ 4

theorem Fq_hom : Fq.IsHomogeneous 4 := by
  have hx := isHomogeneous_X ℚ (0 : Fin 3)
  have hy := isHomogeneous_X ℚ (1 : Fin 3)
  have hz := isHomogeneous_X ℚ (2 : Fin 3)
  have hA : IsHomogeneous (X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 - X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) 2 :=
    (((hx.pow 2).add (hx.mul hy)).sub (hy.pow 2)).sub (hz.pow 2)
  have hB : IsHomogeneous (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) 2 :=
    ((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)
  unfold Fq
  exact (hA.mul hB).add (hz.pow 4)

theorem evalFq (w : Fin 3 → ℚ) : eval w Fq =
    (w 0 ^ 2 + w 0 * w 1 - w 1 ^ 2 - w 2 ^ 2) * (w 0 ^ 2 + w 0 * w 1 + w 1 ^ 2) + w 2 ^ 4 := by
  simp only [Fq, map_add, map_sub, map_mul, map_pow, eval_X]

theorem d0 (v : Fin 3 → ℂ) : aeval v (pderiv 0 Fq) =
    4 * v 0 ^ 3 + 6 * v 0 ^ 2 * v 1 + 2 * v 0 * v 1 ^ 2 - 2 * v 0 * v 2 ^ 2 - v 1 * v 2 ^ 2 := by
  simp [Fq, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem d1 (v : Fin 3 → ℂ) : aeval v (pderiv 1 Fq) =
    2 * v 0 ^ 3 + 2 * v 0 ^ 2 * v 1 - 4 * v 1 ^ 3 - v 0 * v 2 ^ 2 - 2 * v 1 * v 2 ^ 2 := by
  simp [Fq, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem d2 (v : Fin 3 → ℂ) : aeval v (pderiv 2 Fq) =
    4 * v 2 ^ 3 - 2 * v 0 ^ 2 * v 2 - 2 * v 0 * v 1 * v 2 - 2 * v 1 ^ 2 * v 2 := by
  simp [Fq, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem Fq_smooth : IsSmoothPlaneCurve Fq := by
  intro v hv _
  by_contra hcon
  have hall : ∀ i, aeval v (pderiv i Fq) = 0 := fun i => by_contra fun h => hcon ⟨i, h⟩
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  rw [d0] at h0
  rw [d1] at h1
  rw [d2] at h2
  have ha : v 0 ^ 7 = 0 := by
    linear_combination ((229/1380 : ℂ) * v 2 ^ 4 + (1583/2760 : ℂ) * v 1 ^ 2 * v 2 ^ 2 + (29/60 : ℂ) * v 1 ^ 4 + (-947/5520 : ℂ) * v 0 * v 1 * v 2 ^ 2 + (-7/15 : ℂ) * v 0 * v 1 ^ 3 + (-611/3680 : ℂ) * v 0 ^ 2 * v 2 ^ 2 + (23/120 : ℂ) * v 0 ^ 2 * v 1 ^ 2 + (-3/8 : ℂ) * v 0 ^ 3 * v 1 + (1/4 : ℂ) * v 0 ^ 4) * h0
      + ((-19/115 : ℂ) * v 2 ^ 4 + (-11/138 : ℂ) * v 1 ^ 2 * v 2 ^ 2 + (101/11040 : ℂ) * v 0 * v 1 * v 2 ^ 2 + (29/120 : ℂ) * v 0 * v 1 ^ 3 + (1071/1840 : ℂ) * v 0 ^ 2 * v 2 ^ 2 + (59/120 : ℂ) * v 0 ^ 2 * v 1 ^ 2) * h1
      + ((-227/5520 : ℂ) * v 1 * v 2 ^ 3 + (-227/2760 : ℂ) * v 1 ^ 3 * v 2 + (1/24 : ℂ) * v 0 * v 2 ^ 3 + (7/48 : ℂ) * v 0 * v 1 ^ 2 * v 2) * h2
  have hb : v 1 ^ 7 = 0 := by
    linear_combination ((-17/230 : ℂ) * v 2 ^ 4 + (-103/5520 : ℂ) * v 1 ^ 2 * v 2 ^ 2 + (2/15 : ℂ) * v 1 ^ 4 + (119/3680 : ℂ) * v 0 * v 1 * v 2 ^ 2 + (-1/60 : ℂ) * v 0 * v 1 ^ 3 + (119/1840 : ℂ) * v 0 ^ 2 * v 2 ^ 2 + (-1/30 : ℂ) * v 0 ^ 2 * v 1 ^ 2) * h0
      + ((17/115 : ℂ) * v 2 ^ 4 + (11/2208 : ℂ) * v 1 ^ 2 * v 2 ^ 2 + (-1/4 : ℂ) * v 1 ^ 4 + (-119/920 : ℂ) * v 0 * v 1 * v 2 ^ 2 + (1/15 : ℂ) * v 0 * v 1 ^ 3 + (-119/920 : ℂ) * v 0 ^ 2 * v 2 ^ 2 + (1/15 : ℂ) * v 0 ^ 2 * v 1 ^ 2) * h1
      + ((51/920 : ℂ) * v 1 * v 2 ^ 3 + (319/1840 : ℂ) * v 1 ^ 3 * v 2) * h2
  have hc : v 2 ^ 7 = 0 := by
    linear_combination ((20/69 : ℂ) * v 1 * v 2 ^ 3 + (-2/23 : ℂ) * v 1 ^ 3 * v 2 + (1/12 : ℂ) * v 0 * v 2 ^ 3 + (-1/23 : ℂ) * v 0 * v 1 ^ 2 * v 2 + (-2/23 : ℂ) * v 0 ^ 2 * v 1 * v 2) * h0
      + ((-137/276 : ℂ) * v 1 * v 2 ^ 3 + (5/23 : ℂ) * v 1 ^ 3 * v 2 + (4/23 : ℂ) * v 0 * v 1 ^ 2 * v 2 + (4/23 : ℂ) * v 0 ^ 2 * v 1 * v 2) * h1
      + ((1/4 : ℂ) * v 2 ^ 4 + (-7/138 : ℂ) * v 1 ^ 2 * v 2 ^ 2 + (-10/23 : ℂ) * v 1 ^ 4 + (1/6 : ℂ) * v 0 * v 1 * v 2 ^ 2 + (1/6 : ℂ) * v 0 ^ 2 * v 2 ^ 2) * h2
  have ha' : v 0 = 0 := (pow_eq_zero_iff (by norm_num)).1 ha
  have hb' : v 1 = 0 := (pow_eq_zero_iff (by norm_num)).1 hb
  have hc' : v 2 = 0 := (pow_eq_zero_iff (by norm_num)).1 hc
  apply hv
  funext i
  fin_cases i <;> simp [ha', hb', hc']

theorem mod2 : ∀ a b c : ZMod 2,
    (a ^ 2 + a * b - b ^ 2 - c ^ 2) * (a ^ 2 + a * b + b ^ 2) + c ^ 4 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  decide

theorem intF : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs ≤ n →
    (x ^ 2 + x * y - y ^ 2 - z ^ 2) * (x ^ 2 + x * y + y ^ 2) + z ^ 4 = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by
  intro n
  induction n with
  | zero =>
    intro x y z h _
    omega
  | succ n ih =>
    intro x y z h hP
    have hc := congrArg (Int.cast : ℤ → ZMod 2) hP
    push_cast at hc
    obtain ⟨hx, hy, hz⟩ := mod2 _ _ _ hc
    obtain ⟨x', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
    obtain ⟨y', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).1 hy
    obtain ⟨z', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).1 hz
    have hP' : (x' ^ 2 + x' * y' - y' ^ 2 - z' ^ 2) * (x' ^ 2 + x' * y' + y' ^ 2) + z' ^ 4 = 0 := by
      push_cast at hP
      have h16 : (16 : ℤ) * ((x' ^ 2 + x' * y' - y' ^ 2 - z' ^ 2) * (x' ^ 2 + x' * y' + y' ^ 2)
          + z' ^ 4) = 0 := by linear_combination hP
      exact (mul_eq_zero.1 h16).resolve_left (by norm_num)
    obtain ⟨hx', hy', hz'⟩ := ih x' y' z' (by omega) hP'
    subst hx' hy' hz'
    simp

theorem num_zero (q : ℚ) (d1 d2 : ℕ) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0)
    (h : q.num * ((d1 : ℤ) * (d2 : ℤ)) = 0) : q = 0 := by
  rcases mul_eq_zero.1 h with h3 | h3
  · exact Rat.num_eq_zero.1 h3
  · exfalso
    exact mul_ne_zero (by exact_mod_cast h1) (by exact_mod_cast h2) h3

theorem ratF (a b c : ℚ)
    (h : (a ^ 2 + a * b - b ^ 2 - c ^ 2) * (a ^ 2 + a * b + b ^ 2) + c ^ 4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ea : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
  have eb : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
  have ec : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
  have key := intF _ (a.num * ((b.den : ℤ) * (c.den : ℤ))) (b.num * ((a.den : ℤ) * (c.den : ℤ)))
    (c.num * ((a.den : ℤ) * (b.den : ℤ))) le_rfl (by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [ea, eb, ec]
      linear_combination ((a.den : ℚ) * b.den * c.den) ^ 4 * h)
  obtain ⟨hx, hy, hz⟩ := key
  exact ⟨num_zero a _ _ b.den_ne_zero c.den_ne_zero hx, num_zero b _ _ a.den_ne_zero c.den_ne_zero hy,
    num_zero c _ _ a.den_ne_zero b.den_ne_zero hz⟩

theorem conic_pts : ∀ n : ℕ, ∃ x y : ℤ, 1 ≤ x ∧ (n : ℤ) ≤ y ∧ x ^ 2 + x * y - y ^ 2 = 1 := by
  intro n
  induction n with
  | zero => exact ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨x, y, hx, hy, h⟩ := ih
    exact ⟨x + y, x + 2 * y, by omega, by omega, by linear_combination h⟩

theorem main' : ¬ (
    ∀ (d : ℕ) (F : MvPolynomial (Fin 3) ℚ), 4 ≤ d → F.IsHomogeneous d →
    IsSmoothPlaneCurve F → (∀ v : Fin 3 → ℚ, eval v F = 0 → v = 0) →
    ∃ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop ∧ ∃ c : ℝ, 0 < c ∧
      ∀ v : Fin 3 → ℤ, c * g (H v) ≤ |((eval (fun i => (v i : ℚ)) F : ℚ) : ℝ)|
   ) := by
  intro hmain
  obtain ⟨g, hg, c, hc, hb⟩ := hmain 4 Fq le_rfl Fq_hom Fq_smooth (by
    intro v hv
    rw [evalFq] at hv
    obtain ⟨h0, h1, h2⟩ := ratF _ _ _ hv
    funext i
    fin_cases i <;> simp [h0, h1, h2])
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hg (2 / c))
  obtain ⟨x, y, hx, hy, hxy⟩ := conic_pts N
  have h1 := hb ![x, y, 1]
  have hH : N ≤ H ![x, y, 1] := by
    have hy' : N ≤ y.natAbs := by omega
    exact le_trans hy' (le_max_of_le_right (le_max_left _ _))
  have hgN := hN (H ![x, y, 1]) hH
  have hval : eval (fun i => ((![x, y, 1] : Fin 3 → ℤ) i : ℚ)) Fq = 1 := by
    rw [evalFq]
    have hq : (x : ℚ) ^ 2 + x * y - y ^ 2 = 1 := by exact_mod_cast hxy
    show ((x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) - (y : ℚ) ^ 2 - ((1 : ℤ) : ℚ) ^ 2)
      * ((x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) + (y : ℚ) ^ 2) + ((1 : ℤ) : ℚ) ^ 4 = 1
    push_cast
    linear_combination ((x : ℚ) ^ 2 + x * y + y ^ 2) * hq
  rw [hval, Rat.cast_one, abs_one] at h1
  have h2 := mul_le_mul_of_nonneg_left hgN hc.le
  have e : c * (2 / c) = 2 := by field_simp
  rw [e] at h2
  linarith

end OMA.MO185349C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349_c2.main) := by
  exact OMA.MO185349C2.main'
