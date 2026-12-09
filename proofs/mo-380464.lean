import OMAStatements.S_mo_380464
import Mathlib

namespace OMA.MO380464

open OMA.S_mo_380464
open MeasureTheory

noncomputable def Plin (n : ℕ) : Hilbert →ₗ[ℂ] Hilbert where
  toFun x := lp.single 2 n (x n)
  map_add' x y := by
    rw [lp.coeFn_add, Pi.add_apply, lp.single_add]
  map_smul' c x := by
    rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, lp.single_smul]

noncomputable def P (n : ℕ) : Operators :=
  (Plin n).mkContinuous 1 (fun x => by
    rw [one_mul]
    show ‖(lp.single 2 n (x n) : Hilbert)‖ ≤ ‖x‖
    rw [lp.norm_single (by norm_num)]
    exact lp.norm_apply_le_norm (by norm_num) x n)

theorem P_apply (n : ℕ) (x : Hilbert) : P n x = lp.single 2 n (x n) := rfl

noncomputable def evLin (m : ℕ) : Hilbert →ₗ[ℂ] ℂ where
  toFun x := x m
  map_add' x y := by
    rw [lp.coeFn_add, Pi.add_apply]
  map_smul' c x := by
    rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]

noncomputable def ev (m : ℕ) : Hilbert →L[ℂ] ℂ :=
  (evLin m).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) x m)

theorem sum_bound (F : Finset ℕ) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    ‖∑ n ∈ F, c n • P n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have h1 : (∑ n ∈ F, c n • P n) x = ∑ n ∈ F, (lp.single 2 n (c n * x n) : Hilbert) := by
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro n _
    rw [ContinuousLinearMap.smul_apply, P_apply, ← lp.single_smul, smul_eq_mul]
  rw [h1]
  have h2 := lp.norm_sum_single (p := 2) (E := fun _ : ℕ => ℂ) (by norm_num)
    (fun n => c n * x n) F
  have h3 := lp.sum_rpow_le_norm_rpow (by norm_num) x F
  have h4 : ∑ n ∈ F, ‖c n * x n‖ ^ (2 : ENNReal).toReal ≤
      ∑ n ∈ F, ‖x n‖ ^ (2 : ENNReal).toReal := by
    apply Finset.sum_le_sum
    intro n _
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    rw [norm_mul]
    calc ‖c n‖ * ‖x n‖ ≤ 1 * ‖x n‖ := mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)
      _ = ‖x n‖ := one_mul _
  have h5 : ‖∑ n ∈ F, (lp.single 2 n (c n * x n) : Hilbert)‖ ^ (2 : ENNReal).toReal ≤
      ‖x‖ ^ (2 : ENNReal).toReal := by
    rw [h2]
    exact le_trans h4 h3
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h5

theorem weak_summable (φ : Operators →L[ℂ] ℂ) : Summable (fun n => ‖φ (P n)‖) := by
  apply summable_of_sum_le (c := ‖φ‖) (fun n => norm_nonneg _)
  intro F
  have hc : ∀ n, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * φ (P n) = (‖φ (P n)‖ : ℂ) := by
    intro n
    by_cases h0 : φ (P n) = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · refine ⟨(‖φ (P n)‖ : ℂ) / φ (P n), ?_, by field_simp⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h0)]
  choose c hc1 hc2 using hc
  have h1 : ((∑ n ∈ F, ‖φ (P n)‖ : ℝ) : ℂ) = φ (∑ n ∈ F, c n • P n) := by
    rw [map_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    rw [map_smul, smul_eq_mul, hc2]
  have h2 : ‖φ (∑ n ∈ F, c n • P n)‖ ≤ ‖φ‖ * 1 :=
    le_trans (φ.le_opNorm _) (mul_le_mul_of_nonneg_left (sum_bound F c hc1) (norm_nonneg _))
  rw [← h1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun n _ => norm_nonneg _)), mul_one] at h2
  exact h2

theorem weak_integrable (φ : Operators →L[ℂ] ℂ) :
    Integrable (fun n => φ (P n)) Measure.count :=
  integrable_count_iff.mpr (weak_summable φ)

theorem T_id (T : Operators)
    (hT : ∀ φ : Operators →L[ℂ] ℂ, ∫ n, φ (P n) ∂Measure.count = φ T) : T = 1 := by
  refine ContinuousLinearMap.ext (fun x => lp.ext (funext (fun m => ?_)))
  have h := hT ((ev m).comp (ContinuousLinearMap.apply ℂ Hilbert x))
  rw [integral_countable (weak_integrable _)] at h
  have h2 : ∀ n, (Measure.count : Measure ℕ).real {n} •
      ((ev m).comp (ContinuousLinearMap.apply ℂ Hilbert x)) (P n) =
        if n = m then x m else 0 := by
    intro n
    rw [count_real_singleton, one_smul]
    show (lp.single 2 n (x n) : Hilbert) m = _
    by_cases hnm : n = m
    · rw [if_pos hnm, hnm, lp.single_apply_self]
    · rw [if_neg hnm, lp.single_apply_ne _ _ _ (fun h => hnm h.symm)]
  rw [tsum_congr h2, tsum_ite_eq] at h
  exact h.symm

theorem span_vanish (A : Operators) (hA : A ∈ Submodule.span ℂ (Set.range P)) :
    ∃ M : ℕ, ∀ m, M ≤ m → A (lp.single 2 m (1 : ℂ)) = 0 := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨n, rfl⟩ := hA
    refine ⟨n + 1, fun m hm => ?_⟩
    rw [P_apply, lp.single_apply_ne _ _ _ (by omega), lp.single_zero]
  | zero => exact ⟨0, fun m _ => rfl⟩
  | add A B _ _ hA hB =>
    obtain ⟨M1, h1⟩ := hA
    obtain ⟨M2, h2⟩ := hB
    refine ⟨max M1 M2, fun m hm => ?_⟩
    rw [ContinuousLinearMap.add_apply, h1 m (le_trans (le_max_left _ _) hm),
      h2 m (le_trans (le_max_right _ _) hm), add_zero]
  | smul c A _ hA =>
    obtain ⟨M, h⟩ := hA
    exact ⟨M, fun m hm => by rw [ContinuousLinearMap.smul_apply, h m hm, smul_zero]⟩

theorem one_notMem :
    (1 : Operators) ∉ ((Submodule.span ℂ (Set.range P)).topologicalClosure : Set Operators) := by
  intro h
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at h
  obtain ⟨A, hA, hd⟩ := h 1 one_pos
  obtain ⟨M, hM⟩ := span_vanish A hA
  have h1 : (1 - A) (lp.single 2 M (1 : ℂ)) = lp.single 2 M (1 : ℂ) := by
    rw [ContinuousLinearMap.sub_apply, hM M le_rfl, sub_zero, ContinuousLinearMap.one_apply]
  have h2 := (1 - A).le_opNorm (lp.single 2 M (1 : ℂ))
  rw [h1, lp.norm_single (by norm_num), norm_one, mul_one] at h2
  rw [dist_eq_norm] at hd
  linarith

theorem exists_sing : ∃ g : Operators →L[ℂ] ℂ, (∀ n, g (P n) = 0) ∧ g 1 ≠ 0 := by
  have hconv : Convex ℝ ((Submodule.span ℂ (Set.range P)).topologicalClosure : Set Operators) :=
    ((Submodule.span ℂ (Set.range P)).topologicalClosure.restrictScalars ℝ).convex
  obtain ⟨g, u, hgx, hgt⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hconv
    (Submodule.isClosed_topologicalClosure _) one_notMem
  have hgx' : (g 1).re < u := hgx
  have hgt' : ∀ b ∈ (Submodule.span ℂ (Set.range P)).topologicalClosure, u < (g b).re := hgt
  have hu : u < 0 := by
    have h0 := hgt' 0 (Submodule.zero_mem _)
    rwa [map_zero, Complex.zero_re] at h0
  have hre : ∀ b ∈ (Submodule.span ℂ (Set.range P)).topologicalClosure, (g b).re = 0 := by
    intro b hb
    by_contra hne
    have h1 := hgt' (((u / (g b).re : ℝ) : ℂ) • b) (Submodule.smul_mem _ _ hb)
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, div_mul_cancel₀ _ hne] at h1
    exact lt_irrefl u h1
  refine ⟨g, fun n => ?_, ?_⟩
  · have hP : P n ∈ (Submodule.span ℂ (Set.range P)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    have h1 := hre (P n) hP
    have h2 := hre (Complex.I • P n) (Submodule.smul_mem _ _ hP)
    rw [map_smul, smul_eq_mul, Complex.I_mul_re] at h2
    apply Complex.ext
    · rw [h1, Complex.zero_re]
    · rw [Complex.zero_im]
      linarith
  · intro h0
    rw [h0, Complex.zero_re] at hgx'
    linarith

theorem main' : ∃ f : ℕ → Operators,
    (∀ φ : Operators →L[ℂ] ℂ, MeasureTheory.Integrable (fun n => φ (f n)) .count) ∧
    ¬ (∀ s : Set ℕ, MeasurableSet s → ∃ T : Operators,
      ∀ φ : Operators →L[ℂ] ℂ,
        (∫ n in s, φ (f n) ∂MeasureTheory.Measure.count) = φ T) := by
  refine ⟨P, weak_integrable, ?_⟩
  intro h
  obtain ⟨T, hT⟩ := h Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hT
  have hT1 := T_id T hT
  obtain ⟨g, hg0, hg1⟩ := exists_sing
  have h2 := hT g
  rw [hT1] at h2
  have h3 : (fun n => g (P n)) = fun _ => (0 : ℂ) := funext hg0
  rw [h3, integral_zero] at h2
  exact hg1 h2.symm

end OMA.MO380464

theorem OMA.solution : type_of% @OMA.S_mo_380464.main := by
  exact OMA.MO380464.main'
