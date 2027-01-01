import OMAStatements.S_mo_417927_c2
import Mathlib

namespace C2_417927
open MeasureTheory Set

lemma young (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (n + 1) * (a * b ^ n) ≤ a ^ (n + 1) + n * b ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih ha
    have h2 : 0 ≤ (n + 1 : ℝ) * b ^ n * (b - a) ^ 2 := by positivity
    push_cast
    have e : a ^ (n + 1 + 1) + ((n : ℝ) + 1) * b ^ (n + 1 + 1) - ((n : ℝ) + 1 + 1) * (a * b ^ (n + 1))
      = a * (a ^ (n + 1) + n * b ^ (n + 1)) - a * ((n + 1) * (a * b ^ n))
        + (n + 1 : ℝ) * b ^ n * (b - a) ^ 2 := by ring
    linarith

lemma both (f f' f'' g : ℝ → ℝ)
    (hf : ∀ x, f (x + 1) = f x) (hg : ∀ x, g (x + 1) = g x)
    (d1 : ∀ x, HasDerivAt f (f' x) x) (d2 : ∀ x, HasDerivAt f' (f'' x) x)
    (c2 : Continuous f'') (cg : Continuous g) (h0 : ∀ x, 0 ≤ f x)
    (hpde : ∀ x, -f'' x ≤ g x * f x - f x ^ 2) :
    (∀ p : ℕ, 2 ≤ p → ∫ x in (0 : ℝ)..1, f x ^ p ≤ ∫ x in (0 : ℝ)..1, |g x| ^ p) ∧
      (∀ x, f x ≤ Real.sqrt (∫ y in (0 : ℝ)..1, g y ^ 2) +
        (∫ y in (0 : ℝ)..1, g y ^ 2) / 8) := by
  have c0 : Continuous f := continuous_iff_continuousAt.mpr fun x => (d1 x).continuousAt
  have c1 : Continuous f' := continuous_iff_continuousAt.mpr fun x => (d2 x).continuousAt
  have hf' : ∀ x, f' (x + 1) = f' x := by
    intro x
    have h1 := (d1 (x + 1)).comp_add_const x 1
    simp only [hf] at h1
    exact h1.unique (d1 x)
  have ii : ∀ {h : ℝ → ℝ}, Continuous h → ∀ a b : ℝ, IntervalIntegrable h volume a b :=
    fun hh a b => hh.intervalIntegrable a b
  have A : ∀ p : ℕ, 2 ≤ p → ∫ x in (0 : ℝ)..1, f x ^ p ≤ ∫ x in (0 : ℝ)..1, |g x| ^ p := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    have hk : (0 : ℝ) < k + 2 := by positivity
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := fun x => f x ^ k) (u' := fun x => k * f x ^ (k - 1) * f' x) (v := f') (v' := f'')
      (fun x _ => (d1 x).fun_pow k) (fun x _ => d2 x)
      (ii (by fun_prop) _ _) (ii c2 _ _)
    have e0 : f 1 = f 0 := by simpa using hf 0
    have e1 : f' 1 = f' 0 := by simpa using hf' 0
    rw [e0, e1, sub_self, zero_sub] at parts
    have nn : 0 ≤ ∫ x in (0 : ℝ)..1, (k * f x ^ (k - 1) * f' x) * f' x := by
      refine intervalIntegral.integral_nonneg zero_le_one fun x _ => ?_
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (h0 x) (k - 1)))
        (mul_self_nonneg (f' x))
      linarith
    have mono : ∫ x in (0 : ℝ)..1, (k + 2) * -(f x ^ k * f'' x) ≤
        ∫ x in (0 : ℝ)..1, (|g x| ^ (k + 2) - f x ^ (k + 2)) := by
      refine intervalIntegral.integral_mono_on zero_le_one (ii (by fun_prop) _ _)
        (ii (by fun_prop) _ _) fun x _ => ?_
      have y := young |g x| (f x) (abs_nonneg _) (h0 x) (k + 1)
      have h1 := mul_le_mul_of_nonneg_left (hpde x) (pow_nonneg (h0 x) k)
      have h2 : g x * f x ^ (k + 1) ≤ |g x| * f x ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (h0 x) _)
      have h3 : -(f x ^ k * f'' x) ≤ |g x| * f x ^ (k + 1) - f x ^ (k + 2) := by
        have e : f x ^ k * (g x * f x - f x ^ 2) = g x * f x ^ (k + 1) - f x ^ (k + 2) := by ring
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hk.le
      push_cast at y
      have e : k + 1 + 1 = k + 2 := rfl
      rw [e] at y
      linarith
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, parts,
      intervalIntegral.integral_sub (ii (by fun_prop) _ _) (ii (by fun_prop) _ _)] at mono
    have := mul_nonneg hk.le nn
    linarith
  refine ⟨A, ?_⟩
  set G := ∫ y in (0 : ℝ)..1, g y ^ 2 with hG
  obtain ⟨x0, -, hx0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one' ℝ))
    c0.continuousOn
  have pf : Function.Periodic f 1 := hf
  have hmax : ∀ x, f x ≤ f x0 := by
    intro x
    obtain ⟨y, hy, hxy⟩ := pf.exists_mem_Ico₀ one_pos x
    rw [hxy]
    exact hx0 ⟨hy.1, hy.2.le⟩
  have crit : f' x0 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) (d1 x0)
  have pg : Function.Periodic (fun y => g y ^ 2) 1 := fun y => by simp only [hg]
  have hGx : ∫ y in x0..(x0 + 1), g y ^ 2 = G := by
    rw [pg.intervalIntegral_add_eq x0 0, zero_add]
  have hder : ∀ y ∈ Icc x0 (x0 + 1), -(G / 4) ≤ f' y := by
    intro y hy
    have h1 : ∫ z in x0..y, f'' z = f' y - f' x0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => d2 z) (ii c2 _ _)
    have h2 : ∫ z in x0..y, -(1 / 4) * g z ^ 2 ≤ ∫ z in x0..y, f'' z := by
      refine intervalIntegral.integral_mono_on hy.1 (ii (by fun_prop) _ _) (ii c2 _ _)
        fun z _ => ?_
      nlinarith [hpde z, sq_nonneg (g z / 2 - f z)]
    have h3 : ∫ z in x0..y, g z ^ 2 ≤ ∫ z in x0..(x0 + 1), g z ^ 2 := by
      refine intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (Filter.Eventually.of_forall fun z => sq_nonneg (g z)) (ii (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul] at h2
    linarith
  have low : ∀ y ∈ Icc x0 (x0 + 1), f x0 - G / 4 * (y - x0) ≤ f y := by
    intro y hy
    have h1 : ∫ z in x0..y, f' z = f y - f x0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => d1 z) (ii c1 _ _)
    have h2 : ∫ z in x0..y, -(G / 4) ≤ ∫ z in x0..y, f' z :=
      intervalIntegral.integral_mono_on hy.1 (ii (by fun_prop) _ _) (ii c1 _ _)
        fun z hz => hder z ⟨hz.1, hz.2.trans hy.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  have mean : f x0 - G / 8 ≤ ∫ y in (0 : ℝ)..1, f y := by
    have h1 : ∫ y in x0..(x0 + 1), (f x0 - G / 4 * (y - x0)) ≤ ∫ y in x0..(x0 + 1), f y :=
      intervalIntegral.integral_mono_on (by linarith) (ii (by fun_prop) _ _) (ii c0 _ _) low
    have h2 : ∫ y in x0..(x0 + 1), (f x0 - G / 4 * (y - x0)) = f x0 - G / 8 := by
      have hd : ∀ y ∈ uIcc x0 (x0 + 1), HasDerivAt
          (fun y => f x0 * y - G / 8 * (y - x0) ^ 2) (f x0 - G / 4 * (y - x0)) y := by
        intro y _
        have := ((hasDerivAt_id y).const_mul (f x0)).sub
          ((((hasDerivAt_id y).sub_const x0).pow 2).const_mul (G / 8))
        convert! this using 1
        simp
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii (by fun_prop) _ _)]
      ring
    rw [h2, pf.intervalIntegral_add_eq x0 0, zero_add] at h1
    exact h1
  have cs : ∫ y in (0 : ℝ)..1, f y ≤ Real.sqrt G := by
    set m := ∫ y in (0 : ℝ)..1, f y with hm
    apply Real.le_sqrt_of_sq_le
    have h1 : 0 ≤ ∫ y in (0 : ℝ)..1, (f y - m) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun y _ => sq_nonneg _
    have h2 : ∫ y in (0 : ℝ)..1, (f y - m) ^ 2 = (∫ y in (0 : ℝ)..1, f y ^ 2) - m ^ 2 := by
      have e : ∀ y, (f y - m) ^ 2 = f y ^ 2 - 2 * m * f y + m ^ 2 := fun y => by ring
      simp only [e]
      rw [intervalIntegral.integral_add (ii (by fun_prop) _ _) (ii (by fun_prop) _ _),
        intervalIntegral.integral_sub (ii (by fun_prop) _ _) (ii (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, ← hm, intervalIntegral.integral_const]
      simp
      ring
    have h3 := A 2 le_rfl
    simp only [sq_abs] at h3
    linarith
  intro x
  linarith [hmax x]

end C2_417927

theorem OMA.solution : type_of% @OMA.S_mo_417927_c2.main := C2_417927.both
