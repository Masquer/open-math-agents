import OMAStatements.S_arxiv_2411_03006_c2
import Mathlib

namespace Y3_03006
open scoped Pointwise
open Matrix OMA.S_arxiv_2411_03006_c2

lemma ray {d : ℕ} {P : Set (Fin d → ℝ)} (hP : Bornology.IsBounded P) (p w : Fin d → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → p + t • w ∈ P) : w = 0 := by
  obtain ⟨M, hM⟩ := hP.exists_norm_le
  by_contra hw
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (h 0 le_rfl))
  have h1 := hM _ (h ((2 * M + 1) / ‖w‖) (by positivity))
  have h2 := hM _ (h 0 le_rfl)
  have h3 : ‖((2 * M + 1) / ‖w‖) • w‖ = 2 * M + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have h4 : ((2 * M + 1) / ‖w‖) • w = (p + ((2 * M + 1) / ‖w‖) • w) - (p + (0 : ℝ) • w) := by simp
  rw [h4] at h3
  have := norm_sub_le (p + ((2 * M + 1) / ‖w‖) • w) (p + (0 : ℝ) • w)
  linarith

lemma lower {d m : ℕ} {P : Set (Fin d → ℝ)} (hb : Bornology.IsBounded P) (hn : P.Nontrivial) (h : EF m P) :
    Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ m := by
  obtain ⟨N, p, A, b, C, e, π, rfl⟩ := h
  set Q : Set (Fin N → ℝ) := {y | A *ᵥ y ≤ b ∧ C *ᵥ y = e} with hQ
  obtain ⟨_, ⟨y0, hy0, rfl⟩⟩ := hn.nonempty
  let V : Submodule ℝ (Fin N → ℝ) := LinearMap.ker C.mulVecLin
  let A' : V →ₗ[ℝ] (Fin m → ℝ) := A.mulVecLin.comp V.subtype
  let q : V →ₗ[ℝ] (Fin d → ℝ) := π.linear.comp V.subtype
  have key : ∀ z : V, A' z ≤ 0 → q z = 0 := by
    intro z hz
    refine ray hb (π y0) (q z) fun t ht => ?_
    refine ⟨y0 + t • z.1, ⟨?_, ?_⟩, ?_⟩
    · have hz' : A *ᵥ z.1 ≤ 0 := hz
      rw [mulVec_add, mulVec_smul]
      intro i
      have h1 := hy0.1 i
      have h2 := mul_nonneg ht (neg_nonneg.2 (hz' i))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
      linarith
    · have hz' : C *ᵥ z.1 = 0 := z.2
      rw [mulVec_add, mulVec_smul, hz', smul_zero, add_zero]; exact hy0.2
    · have := π.map_vadd y0 (t • z.1)
      rw [vadd_eq_add, vadd_eq_add, add_comm] at this
      rw [this, map_smul, add_comm]; rfl
  have hspan : vectorSpan ℝ (π '' Q) ≤ LinearMap.range q := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
    refine ⟨⟨y - y', ?_⟩, ?_⟩
    · change C *ᵥ (y - y') = 0
      rw [mulVec_sub, hy.2, hy'.2, sub_self]
    · exact π.linearMap_vsub y y'
  have hker : LinearMap.ker A' ≤ LinearMap.ker q := fun z hz => key z (le_of_eq hz)
  have r1 := LinearMap.finrank_range_add_finrank_ker A'
  have r2 := LinearMap.finrank_range_add_finrank_ker q
  have r3 := Submodule.finrank_mono hker
  have r4 := Submodule.finrank_mono hspan
  have r5 := Submodule.finrank_le (LinearMap.range A')
  rw [Module.finrank_fin_fun] at r5
  by_contra hlt
  have htop : LinearMap.range A' = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fin_fun]; omega
  obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 htop (fun _ => -1)
  have hz0 : q z = 0 := key z (by rw [hz]; intro i; simp)
  have hall : ∀ z', q z' = 0 := by
    intro z'
    have h1 := key (z' + ‖A' z'‖ • z) (by
      rw [map_add, map_smul, hz]
      intro i
      have := (le_abs_self _).trans (norm_le_pi_norm (A' z') i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith)
    rwa [map_add, map_smul, hz0, smul_zero, add_zero] at h1
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  obtain ⟨w, hw⟩ := hspan (vsub_mem_vectorSpan ℝ hx hy)
  rw [hall w] at hw
  exact hxy (sub_eq_zero.1 hw.symm)

lemma bdd {d : ℕ} {P : Set (Fin d → ℝ)} (h : IsPolytope P) : Bornology.IsBounded P := by
  obtain ⟨s, -, rfl⟩ := h
  exact isBounded_convexHull.2 s.finite_toSet.isBounded

lemma ne {d : ℕ} {P : Set (Fin d → ℝ)} (h : IsPolytope P) : P.Nonempty := by
  obtain ⟨s, hs, rfl⟩ := h
  exact (convexHull_nonempty_iff).2 (by simpa using hs)

lemma vlower {d m : ℕ} {P : Set (Fin d → ℝ)} (hn : P.Nontrivial) (h : VEF m P) :
    Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ m := by
  obtain ⟨Q, R, a, b, hQ, hR, hs, -, hE, rfl⟩ := h
  obtain ⟨q, hq⟩ := ne hQ
  have hmem : ∀ x ∈ P, x + q ∈ R := fun x hx => hs ▸ Set.add_mem_add hx hq
  have hRn : R.Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    exact ⟨x + q, hmem x hx, y + q, hmem y hy, fun h => hxy (add_right_cancel h)⟩
  have h1 := lower (bdd hR) hRn hE
  have h2 : vectorSpan ℝ P ≤ vectorSpan ℝ R := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have := vsub_mem_vectorSpan ℝ (hmem x hx) (hmem y hy)
    simpa using this
  have := Submodule.finrank_mono h2
  omega

lemma simplexEF {d k : ℕ} (v : Fin (k + 2) → (Fin d → ℝ)) : EF (k + 2) (convexHull ℝ (Set.range v)) := by
  let π : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Fintype.linearCombination ℝ v
  refine ⟨k + 2, 1, -1, 0, fun _ _ => 1, fun _ => 1, π.toAffineMap, ?_⟩
  have h1 : {y : Fin (k + 2) → ℝ | (-1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) *ᵥ y ≤ 0 ∧
      (fun _ _ => 1 : Matrix (Fin 1) (Fin (k + 2)) ℝ) *ᵥ y = fun _ => 1} = stdSimplex ℝ (Fin (k + 2)) := by
    ext y
    simp only [Set.mem_setOf_eq, stdSimplex, neg_mulVec, one_mulVec]
    refine and_congr ?_ ?_
    · exact ⟨fun h i => by have := h i; simp at this; exact this, fun h i => by have := h i; simpa using this⟩
    · constructor
      · intro h; have := congrFun h 0; simpa [mulVec, dotProduct] using this
      · intro h; funext i; simpa [mulVec, dotProduct] using h
  rw [h1, ← convexHull_rangle_single_eq_stdSimplex]
  change _ = π '' _
  rw [π.image_convexHull, ← Set.range_comp]
  congr 2
  funext i
  simp [π, Fintype.linearCombination_apply_single]

lemma zeroEF (d : ℕ) : EF 0 ({0} : Set (Fin d → ℝ)) := by
  refine ⟨0, 0, 0, 0, 0, 0, AffineMap.const ℝ _ 0, ?_⟩
  ext x
  constructor
  · rintro rfl; exact ⟨0, ⟨fun i => i.elim0, funext fun i => i.elim0⟩, rfl⟩
  · rintro ⟨y, -, rfl⟩; rfl

lemma polyS {d k : ℕ} (v : Fin (k + 2) → (Fin d → ℝ)) : IsPolytope (convexHull ℝ (Set.range v)) := by
  classical
  exact ⟨Finset.univ.image v, by simp, by simp⟩

lemma simplex {d k : ℕ} (v : Fin (k + 2) → (Fin d → ℝ)) (hv : AffineIndependent ℝ v) :
      IsLeast {m | EF m (convexHull ℝ (Set.range v))} (k + 2) ∧
      IsLeast {m | VEF m (convexHull ℝ (Set.range v))} (k + 2) := by
  have hn : (convexHull ℝ (Set.range v)).Nontrivial :=
    ⟨v 0, subset_convexHull ℝ _ ⟨0, rfl⟩, v 1, subset_convexHull ℝ _ ⟨1, rfl⟩, fun h => by
      have := hv.injective h; simp at this⟩
  have hr : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Set.range v))) = k + 1 := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    exact hv.finrank_vectorSpan (by simp)
  refine ⟨⟨simplexEF v, fun m hm => ?_⟩, ⟨?_, fun m hm => ?_⟩⟩
  · have := lower (bdd (polyS v)) hn hm
    omega
  · exact ⟨{0}, _, 0, k + 2, ⟨{0}, by simp, by simp⟩, polyS v, by simp, zeroEF d, simplexEF v, by simp⟩
  · have := vlower hn hm
    omega

end Y3_03006

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_03006_c2.main :=
  ⟨fun _ _ _ hP hn h => Y3_03006.lower (Y3_03006.bdd hP) hn h, fun _ _ _ _ hn h => Y3_03006.vlower hn h,
   fun _ _ v hv => Y3_03006.simplex v hv⟩
