import OMAStatements.S_mo_396056_c2
import Mathlib

namespace MO396056

open OMA.S_mo_396056_c2 Metric Filter

lemma K_nonempty : K.Nonempty := ⟨0, Set.mem_insert _ _⟩

/-- On the gap `[a, 2a]` with `a = 2^{-(n+1)}` the distance to `K` is `min (y - a) (2a - y)`. -/
lemma infDist_gap (n : ℕ) (y : ℝ) (h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ y) (h2 : y ≤ (1 / 2 : ℝ) ^ n) :
    infDist y K = min (y - (1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n - y) := by
  set a := (1 / 2 : ℝ) ^ (n + 1)
  set b := (1 / 2 : ℝ) ^ n
  have ha : 0 < a := by positivity
  apply le_antisymm
  · apply le_min
    · have : a ∈ K := Set.mem_insert_of_mem _ ⟨n + 1, rfl⟩
      calc infDist y K ≤ dist y a := infDist_le_dist_of_mem this
        _ = y - a := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    · have : b ∈ K := Set.mem_insert_of_mem _ ⟨n, rfl⟩
      calc infDist y K ≤ dist y b := infDist_le_dist_of_mem this
        _ = b - y := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; ring
  · rw [le_infDist K_nonempty]
    intro k hk
    rcases hk with rfl | ⟨m, rfl⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · rcases le_or_gt (n + 1) m with hm | hm
      · have : (1 / 2 : ℝ) ^ m ≤ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact (min_le_left _ _).trans (by linarith)
      · have : b ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        exact (min_le_right _ _).trans (by linarith)

lemma critical_mid (n : ℕ) :
    IsCritical K (3 / 2 * (1 / 2 : ℝ) ^ (n + 1)) ∧
      infDist (3 / 2 * (1 / 2 : ℝ) ^ (n + 1)) K = (1 / 2 : ℝ) ^ (n + 2) := by
  set a := (1 / 2 : ℝ) ^ (n + 1) with ha_def
  have hb : (1 / 2 : ℝ) ^ n = 2 * a := by rw [ha_def, pow_succ]; ring
  have ha : 0 < a := by positivity
  set x := 3 / 2 * a
  have hval : infDist x K = a / 2 := by
    rw [infDist_gap n x (by simp only [x]; linarith) (by rw [hb]; simp only [x]; linarith), hb]
    simp only [x]
    rw [min_eq_left (by linarith)]; ring
  have hx : x ∉ K := by
    intro hxK
    have := infDist_zero_of_mem hxK
    linarith
  refine ⟨⟨hx, -1, 1, ?_, ?_, by norm_num, by norm_num⟩, ?_⟩
  · have hd : HasDerivWithinAt (fun y : ℝ => 2 * a - y) (-1) (Set.Ici x) x := by
      simpa using ((hasDerivAt_id x).const_sub (2 * a)).hasDerivWithinAt
    apply hd.congr_of_eventuallyEq
    · filter_upwards [Ico_mem_nhdsGE (show x < 2 * a by simp only [x]; linarith)] with y hy
      rw [infDist_gap n y (by simp only [x] at hy; linarith [hy.1]) (by rw [hb]; exact hy.2.le), hb]
      rw [min_eq_right (by simp only [x] at hy; linarith [hy.1])]
    · rw [hval]; simp only [x]; ring
  · have hd : HasDerivWithinAt (fun y : ℝ => y - a) 1 (Set.Iic x) x := by
      simpa using ((hasDerivAt_id x).sub_const a).hasDerivWithinAt
    apply hd.congr_of_eventuallyEq
    · filter_upwards [Ioc_mem_nhdsLE (show a < x by simp only [x]; linarith)] with y hy
      rw [infDist_gap n y hy.1.le (by rw [hb]; simp only [x] at hy; linarith [hy.2]), hb]
      rw [min_eq_left (by simp only [x] at hy; linarith [hy.2])]
    · rw [hval]; simp only [x]; ring
  · rw [hval, ha_def, pow_succ]; ring

end MO396056

open MO396056 OMA.S_mo_396056_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_396056_c2.main := by
  refine ⟨?_, ?_⟩
  · have : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact this.isCompact_insert_range
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨hc, hv⟩ := critical_mid n
    refine ⟨_, hc, ?_, ?_⟩
    · rw [hv]; positivity
    · rw [hv]
      calc (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2) ^ n :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < ε := hn
