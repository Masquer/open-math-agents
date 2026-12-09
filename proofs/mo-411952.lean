import OMAStatements.S_mo_411952
import Mathlib

namespace OMA.MO411952

theorem geom_bound (t : ℝ) (ht : 2 ≤ t) (d : ℕ) : ∑ i ∈ Finset.range d, t ^ i ≤ t ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ t ^ d := pow_nonneg (by linarith) d
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) h0]

theorem exists_scale {k L : Type*} [Field k] [NormedField L] [Algebra k L] [IsAlgClosure k L]
    (x : L) (hx0 : x ≠ 0) (hx1 : ‖x‖ ≠ 1) : ∃ c : k, 1 < ‖algebraMap k L c‖ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨w, hw⟩ : ∃ w : L, 1 < ‖w‖ := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · refine ⟨x⁻¹, ?_⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hx0)).mpr h
    · exact ⟨x, h⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt 2 hw
  have hy : (2 : ℝ) ≤ ‖w ^ n‖ := by
    rw [norm_pow]
    exact hn.le
  have hint : IsIntegral k (w ^ n) :=
    ((IsAlgClosure.isAlgebraic (R := k) (K := L)).isAlgebraic (w ^ n)).isIntegral
  have hmon := minpoly.monic hint
  have hae := minpoly.aeval k (w ^ n)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_smul] at hae
  have hyd := eq_neg_of_add_eq_zero_right hae
  have hnorm : ‖w ^ n‖ ^ (minpoly k (w ^ n)).natDegree ≤
      ∑ i ∈ Finset.range (minpoly k (w ^ n)).natDegree, ‖w ^ n‖ ^ i := by
    rw [← norm_pow, hyd, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Algebra.smul_def, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hcon _)
  have hg := geom_bound ‖w ^ n‖ hy (minpoly k (w ^ n)).natDegree
  linarith

end OMA.MO411952

open OMA.S_mo_411952 OMA.MO411952 in
theorem OMA.solution : type_of% @OMA.S_mo_411952.main := by
  intro k L _ _ _ _ K A _ hA bounds
  refine ⟨?_, ?_⟩
  · intro hKA
    ext r
    constructor
    · intro hr
      have hr' : ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r := hr
      obtain ⟨a, _, ha⟩ := hr' 0 K.zero_mem
      exact le_trans (norm_nonneg _) ha
    · intro hr
      show ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r
      intro z hz
      refine ⟨z, hKA hz, ?_⟩
      rw [sub_self, norm_zero]
      exact hr
  · intro hKA
    obtain ⟨z0, hz0K, hz0A⟩ := SetLike.not_le_iff_exists.mp hKA
    refine ⟨?_, ?_⟩
    · intro htriv
      ext r
      constructor
      · intro hr
        have hr' : ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r := hr
        obtain ⟨a, haA, ha⟩ := hr' z0 hz0K
        have hne : z0 - a ≠ 0 := fun h => hz0A (by rw [sub_eq_zero.mp h]; exact haA)
        rw [htriv _ hne] at ha
        exact ha
      · intro hr
        show ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r
        intro z hz
        refine ⟨0, A.zero_mem, ?_⟩
        rw [sub_zero]
        by_cases hz0 : z = 0
        · rw [hz0, norm_zero]
          exact le_trans zero_le_one hr
        · rw [htriv z hz0]
          exact hr
    · rintro ⟨x, hx0, hx1⟩
      refine ⟨?_, ?_⟩
      · intro hcl
        ext r
        constructor
        · intro hr
          have hr' : ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r := hr
          obtain ⟨a, haA, ha⟩ := hr' z0 hz0K
          have hne : z0 - a ≠ 0 := fun h => hz0A (by rw [sub_eq_zero.mp h]; exact haA)
          exact lt_of_lt_of_le (norm_pos_iff.mpr hne) ha
        · intro hr
          show ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r
          intro z hz
          have hzc : z ∈ closure (A : Set L) := hcl hz
          obtain ⟨a, haA, hd⟩ := Metric.mem_closure_iff.mp hzc r hr
          exact ⟨a, haA, by rw [← dist_eq_norm]; exact hd.le⟩
      · intro hncl
        obtain ⟨z1, hz1K, hz1⟩ := Set.not_subset.mp hncl
        rw [Metric.mem_closure_iff] at hz1
        push_neg at hz1
        obtain ⟨δ, hδ, hδA⟩ := hz1
        obtain ⟨c, hc⟩ := exists_scale (k := k) x hx0 hx1
        ext r
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hr
        have hr' : ∀ z ∈ K, ∃ a ∈ A, ‖z - a‖ ≤ r := hr
        obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (r / δ) hc
        have hC0 : algebraMap k L c ≠ 0 := by
          intro h
          rw [h, norm_zero] at hc
          linarith
        have hCN : algebraMap k L c ^ N ≠ 0 := pow_ne_zero N hC0
        obtain ⟨a, haA, ha⟩ := hr' (algebraMap k L c ^ N * z1)
          (K.mul_mem (pow_mem (K.algebraMap_mem c) N) (SetLike.mem_coe.mp hz1K))
        have ha' : a * (algebraMap k L c ^ N)⁻¹ ∈ A :=
          A.mul_mem haA (A.inv_mem (pow_mem (A.algebraMap_mem c) N))
        have hd := hδA _ (SetLike.mem_coe.mpr ha')
        rw [dist_eq_norm] at hd
        have heq : algebraMap k L c ^ N * z1 - a =
            algebraMap k L c ^ N * (z1 - a * (algebraMap k L c ^ N)⁻¹) := by
          rw [mul_sub, mul_comm a, ← mul_assoc, mul_inv_cancel₀ hCN, one_mul]
        rw [heq, norm_mul, norm_pow] at ha
        have h1 : r < ‖algebraMap k L c‖ ^ N * δ := (div_lt_iff₀ hδ).mp hN
        have h2 : ‖algebraMap k L c‖ ^ N * δ ≤
            ‖algebraMap k L c‖ ^ N * ‖z1 - a * (algebraMap k L c ^ N)⁻¹‖ :=
          mul_le_mul_of_nonneg_left hd (pow_nonneg (norm_nonneg _) N)
        linarith
