import OMAStatements.S_mo_392257_c2
import Mathlib

namespace MO392257C2

open Set OMA.S_mo_392257_c2

/-- Liouville: every non-constant holomorphic `f : ℂ → X` has second coordinate of norm `< 1`. -/
lemma key (f : ℂ → ℂ × ℂ) (hf : f ∈ S) (z : ℂ) : ‖(f z).2‖ < 1 := by
  obtain ⟨hd, hX, a, b, hab⟩ := hf
  have hd2 : Differentiable ℂ (fun z => (f z).2) := hd.snd
  have hd1 : Differentiable ℂ (fun z => (f z).1) := hd.fst
  have hb2 : Bornology.IsBounded (range fun z => (f z).2) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, ?_⟩
    rintro _ ⟨w, rfl⟩
    simpa using (hX w).1.le
  have hc : ∀ w, (f w).2 = (f z).2 := fun w => hd2.apply_eq_apply_of_bounded hb2 w z
  by_contra hlt
  push Not at hlt
  have h1 : ∀ w, 1 < ‖(f w).1‖ := by
    intro w
    by_contra h
    push Not at h
    have := (hX w).2 h
    rw [hc w] at this
    linarith
  have hne : ∀ w, (f w).1 ≠ 0 := fun w h => by
    have := h1 w; rw [h] at this; simp at this; linarith
  have hdg : Differentiable ℂ (fun w => ((f w).1)⁻¹) := hd1.inv hne
  have hbg : Bornology.IsBounded (range fun w => ((f w).1)⁻¹) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ (h1 w).le
  have hg : ((f a).1)⁻¹ = ((f b).1)⁻¹ := hdg.apply_eq_apply_of_bounded hbg a b
  apply hab
  apply Prod.ext
  · exact inv_injective hg
  · rw [hc a, hc b]

lemma X_eq : X = {p : ℂ × ℂ | ‖p.2‖ < 3} ∩ ({p | 1 < ‖p.1‖} ∪ {p | ‖p.2‖ < 1}) := by
  ext p
  simp only [X, mem_ofPred_eq, mem_inter_iff, mem_union]
  constructor
  · rintro ⟨h3, h⟩
    refine ⟨h3, ?_⟩
    by_cases h1 : ‖p.1‖ ≤ 1
    · exact Or.inr (h h1)
    · exact Or.inl (lt_of_not_ge h1)
  · rintro ⟨h3, h | h⟩
    · exact ⟨h3, fun h' => absurd h' (not_le.mpr h)⟩
    · exact ⟨h3, fun _ => h⟩

lemma X_open : IsOpen X := by
  rw [X_eq]
  refine IsOpen.inter ?_ (IsOpen.union ?_ ?_)
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_lt (by fun_prop) continuous_const

lemma union_eq : (⋃ f ∈ S, Set.range f) = {p : ℂ × ℂ | ‖p.2‖ < 1} := by
  ext p
  simp only [mem_iUnion, mem_range, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨f, hf, z, rfl⟩
    exact key f hf z
  · intro hp
    refine ⟨fun z => (z, p.2), ⟨by fun_prop, fun z => ⟨by linarith, fun _ => hp⟩, 0, 1, ?_⟩,
      p.1, rfl⟩
    simp

/-- A convex set `C ⊆ X` containing both endpoints contains the segment. -/
lemma seg_sub {C : Set (ℂ × ℂ)} (hC : Convex ℝ C) (hCX : C ⊆ X) {x y : ℂ × ℂ} (hx : x ∈ C)
    (hy : y ∈ C) : segment ℝ x y ⊆ X :=
  (hC.segment_subset hx hy).trans hCX

lemma Y_convex : Convex ℝ {p : ℂ × ℂ | ‖p.2‖ < 1} := by
  have : {p : ℂ × ℂ | ‖p.2‖ < 1} = (LinearMap.snd ℝ ℂ ℂ) ⁻¹' Metric.ball 0 1 := by
    ext p; simp
  rw [this]
  exact (convex_ball 0 1).linear_preimage _

lemma Y_sub : {p : ℂ × ℂ | ‖p.2‖ < 1} ⊆ X := fun p hp =>
  ⟨by simp only [mem_ofPred_eq] at hp; linarith, fun _ => hp⟩

lemma Z_convex (c : ℂ) : Convex ℝ {p : ℂ × ℂ | p.1 = c ∧ ‖p.2‖ < 3} := by
  have : {p : ℂ × ℂ | p.1 = c ∧ ‖p.2‖ < 3} =
      (LinearMap.fst ℝ ℂ ℂ) ⁻¹' {c} ∩ (LinearMap.snd ℝ ℂ ℂ) ⁻¹' Metric.ball 0 3 := by
    ext p; simp
  rw [this]
  exact ((convex_singleton c).linear_preimage _).inter ((convex_ball 0 3).linear_preimage _)

lemma X_conn : IsConnected X := by
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ X := Y_sub (by simp)
  refine ⟨⟨_, h0⟩, isPreconnected_of_forall ((0 : ℂ), (0 : ℂ)) ?_⟩
  intro y hy
  by_cases h1 : ‖y.1‖ ≤ 1
  · have hyY : y ∈ {p : ℂ × ℂ | ‖p.2‖ < 1} := hy.2 h1
    refine ⟨segment ℝ (0, 0) y, seg_sub Y_convex Y_sub (by simp) hyY, left_mem_segment _ _ _,
      right_mem_segment _ _ _, (convex_segment _ _).isPreconnected⟩
  · push Not at h1
    have hm : (y.1, (0 : ℂ)) ∈ {p : ℂ × ℂ | ‖p.2‖ < 1} := by simp
    have hZX : {p : ℂ × ℂ | p.1 = y.1 ∧ ‖p.2‖ < 3} ⊆ X := by
      rintro p ⟨hp1, hp2⟩
      refine ⟨hp2, fun h => ?_⟩
      rw [hp1] at h
      linarith
    refine ⟨segment ℝ (0, 0) (y.1, 0) ∪ segment ℝ (y.1, 0) y,
      union_subset (seg_sub Y_convex Y_sub (by simp) hm)
        (seg_sub (Z_convex y.1) hZX ⟨rfl, by simp⟩ ⟨rfl, hy.1⟩),
      Or.inl (left_mem_segment _ _ _), Or.inr (right_mem_segment _ _ _), ?_⟩
    exact IsPreconnected.union (y.1, 0) (right_mem_segment _ _ _) (left_mem_segment _ _ _)
      (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected

end MO392257C2

open MO392257C2 OMA.S_mo_392257_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_392257_c2.main := by
  refine ⟨X_open, X_conn, union_eq, ?_, ?_, ?_⟩
  · rw [union_eq]
    have ho : IsOpen {p : ℂ × ℂ | ‖p.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    rw [ho.interior_eq]
    exact ⟨(0, 0), by simp⟩
  · refine ⟨?_, fun h => ?_⟩
    · simp only
      norm_num
    · simp only at h
      norm_num at h
  · rw [union_eq]
    simp only [Set.mem_ofPred_eq, not_lt]
    norm_num
