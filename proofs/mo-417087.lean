import OMAStatements.S_mo_417087
import Mathlib

namespace OMA.MO417087

open OMA.S_mo_417087
open Set
open scoped Pointwise
open Filter Topology

variable {X : Type*} [MetricSpace X]

theorem ev_const {K : Set X} (hK : IsCompact K) {f : X → ℝ}
    (hloc : IsLocallyConstant (fun x : ↥(Kᶜ) => f x)) (x : X) (hx : x ∉ K) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have hopen : IsOpen (Kᶜ) := hK.isClosed.isOpen_compl
  have h1 := (IsLocallyConstant.iff_eventually_eq _).mp hloc ⟨x, hx⟩
  have h2 : Filter.map Subtype.val (𝓝 (⟨x, hx⟩ : ↥(Kᶜ))) = 𝓝 x :=
    hopen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩
  rw [← h2, Filter.eventually_map]
  exact h1

theorem bf_of_sum {g h : X → ℝ} (hg : g ∈ Cf X) (hh : h ∈ Bc X) : g + h ∈ Bf X := by
  obtain ⟨hgc, -, K1, hK1, hfin⟩ := hg
  obtain ⟨K2, hK2, hzero⟩ := hh
  refine ⟨K1 ∪ K2, hK1.union hK2, ?_⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hx2 : x.val ∉ K2 := fun h2 => x.2 (Or.inr h2)
  have hUo : IsOpen ((g '' K1ᶜ) \ {g x.val})ᶜ := (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hmem : g x.val ∈ ((g '' K1ᶜ) \ {g x.val})ᶜ := fun hm => hm.2 rfl
  have hev : ∀ᶠ y : ↥((K1 ∪ K2)ᶜ) in 𝓝 x, g y.val ∈ ((g '' K1ᶜ) \ {g x.val})ᶜ :=
    (hgc.comp continuous_subtype_val).continuousAt.preimage_mem_nhds (hUo.mem_nhds hmem)
  filter_upwards [hev] with y hy
  have hy1 : y.val ∉ K1 := fun h1 => y.2 (Or.inl h1)
  have hy2 : y.val ∉ K2 := fun h2 => y.2 (Or.inr h2)
  have hgy : g y.val = g x.val := by
    by_contra hne
    exact hy ⟨⟨y.val, hy1, rfl⟩, hne⟩
  show g y.val + h y.val = g x.val + h x.val
  rw [hgy, hzero _ hy2, hzero _ hx2]

theorem sum_of_bf [ProperSpace X]
    (hgeo : ∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
        γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y)
    {f : X → ℝ} (hf : f ∈ Bf X) : f ∈ Cf X + Bc X := by
  obtain ⟨K, hK, hloc⟩ := hf
  have hev := ev_const hK hloc
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · refine Set.mem_add.mpr ⟨f, ⟨continuous_of_const (fun x _ => isEmptyElim x), ?_, ∅,
      isCompact_empty, ?_⟩, fun _ => 0, ⟨∅, isCompact_empty, fun _ _ => rfl⟩, ?_⟩
    · rw [Set.range_eq_empty]
      exact Bornology.isBounded_empty
    · exact Set.finite_empty.subset (fun y hy => by obtain ⟨x, -, -⟩ := hy; exact isEmptyElim x)
    · funext x
      exact isEmptyElim x
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall x0
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = max R0 0 := ⟨_, rfl⟩
  have hR : 0 ≤ R := hRdef ▸ le_max_right _ _
  have hR0R : R0 ≤ R := hRdef ▸ le_max_left _ _
  have hKR : ∀ x, R < dist x0 x → x ∉ K := by
    intro x hx hxK
    have h1 := hR0 hxK
    rw [Metric.mem_closedBall, dist_comm] at h1
    linarith
  have hSfin : (f '' Metric.sphere x0 (R + 1)).Finite := by
    obtain ⟨t, -, ht⟩ := (isCompact_sphere x0 (R + 1)).elim_nhds_subcover
      (fun x => {y | f y = f x})
      (fun x hx => hev x (hKR x (by rw [Metric.mem_sphere, dist_comm] at hx; linarith)))
    refine (t.finite_toSet.image f).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact ⟨x, hxt, hyx.symm⟩
  have hfar : ∀ y, R + 1 ≤ dist x0 y → f y ∈ f '' Metric.sphere x0 (R + 1) := by
    intro y hy
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := hgeo x0 y
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → X, ψ = fun s => γ (projIcc 0 (dist x0 y) dist_nonneg s) :=
      ⟨_, rfl⟩
    have hψc : Continuous ψ := by
      rw [hψ]
      exact hγ.continuous.comp continuous_projIcc
    have hψv : ∀ s (hs : s ∈ Icc (0 : ℝ) (dist x0 y)), ψ s = γ ⟨s, hs⟩ := by
      intro s hs
      rw [hψ]
      show γ (projIcc 0 (dist x0 y) dist_nonneg s) = γ ⟨s, hs⟩
      rw [projIcc_of_mem dist_nonneg hs]
    have hψd : ∀ s ∈ Icc (0 : ℝ) (dist x0 y), dist x0 (ψ s) = s := by
      intro s hs
      have h1 : dist (γ ⟨0, le_rfl, dist_nonneg⟩) (γ ⟨s, hs⟩) = s := by
        rw [hγ.dist_eq]
        simp [Subtype.dist_eq, Real.dist_eq, hs.1]
      rw [hγ0] at h1
      rw [hψv s hs]
      exact h1
    have hmemI : ∀ s ∈ Icc (R + 1) (dist x0 y), s ∈ Icc (0 : ℝ) (dist x0 y) :=
      fun s hs => ⟨by linarith [hs.1], hs.2⟩
    have hCK : ∀ s ∈ Icc (R + 1) (dist x0 y), ψ s ∉ K := fun s hs =>
      hKR _ (by rw [hψd s (hmemI s hs)]; linarith [hs.1])
    have hpre : IsPreconnected (ψ '' Icc (R + 1) (dist x0 y)) :=
      isPreconnected_Icc.image ψ hψc.continuousOn
    have hUo : IsOpen {x | x ∉ K ∧ f x = f (ψ (R + 1))} := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx.1, hev x hx.1] with z hz1 hz2
      exact ⟨hz1, hz2.trans hx.2⟩
    have hVo : IsOpen {x | x ∉ K ∧ f x ≠ f (ψ (R + 1))} := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx.1, hev x hx.1] with z hz1 hz2
      exact ⟨hz1, fun h => hx.2 (hz2.symm.trans h)⟩
    have hdisj : Disjoint {x | x ∉ K ∧ f x = f (ψ (R + 1))} {x | x ∉ K ∧ f x ≠ f (ψ (R + 1))} :=
      Set.disjoint_left.mpr (fun x hxU hxV => hxV.2 hxU.2)
    have hcov : ψ '' Icc (R + 1) (dist x0 y) ⊆
        {x | x ∉ K ∧ f x = f (ψ (R + 1))} ∪ {x | x ∉ K ∧ f x ≠ f (ψ (R + 1))} := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases h : f (ψ s) = f (ψ (R + 1))
      · exact Or.inl ⟨hCK s hs, h⟩
      · exact Or.inr ⟨hCK s hs, h⟩
    have hne : (ψ '' Icc (R + 1) (dist x0 y) ∩ {x | x ∉ K ∧ f x = f (ψ (R + 1))}).Nonempty :=
      ⟨ψ (R + 1), ⟨R + 1, ⟨le_rfl, hy⟩, rfl⟩, hCK (R + 1) ⟨le_rfl, hy⟩, rfl⟩
    have hsub := hpre.subset_left_of_subset_union hUo hVo hdisj hcov hne
    have hyC : y ∈ ψ '' Icc (R + 1) (dist x0 y) :=
      ⟨dist x0 y, ⟨hy, le_rfl⟩, (hψv _ ⟨dist_nonneg, le_rfl⟩).trans hγ1⟩
    refine ⟨ψ (R + 1), ?_, (hsub hyC).2.symm⟩
    rw [Metric.mem_sphere, dist_comm]
    exact hψd (R + 1) (hmemI _ ⟨le_rfl, hy⟩)
  have hAc : IsClosed {y : X | R + 1 ≤ dist x0 y} :=
    isClosed_le continuous_const (continuous_const.dist continuous_id)
  have hcontAt : ∀ x, x ∉ K → ContinuousAt f x := fun x hx =>
    (continuousAt_const (y := f x)).congr
      (Filter.EventuallyEq.symm (hev x hx : f =ᶠ[𝓝 x] fun _ => f x))
  have hAK : ∀ y, R + 1 ≤ dist x0 y → y ∉ K := fun y hy => hKR y (by linarith)
  obtain ⟨M, hM⟩ := hSfin.bddAbove
  obtain ⟨m, hm⟩ := hSfin.bddBelow
  obtain ⟨g, hgt, hgf⟩ :=
    ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
      (⟨fun a : ↥{y : X | R + 1 ≤ dist x0 y} => f a.val,
        continuous_iff_continuousAt.mpr (fun a =>
          (hcontAt a.val (hAK a.val a.2)).comp continuous_subtype_val.continuousAt)⟩ :
        C(↥{y : X | R + 1 ≤ dist x0 y}, ℝ))
      (t := Icc (min m 0) (max M 0))
      (fun a => ⟨(min_le_left _ _).trans (hm (hfar a.val a.2)),
        (hM (hfar a.val a.2)).trans (le_max_left _ _)⟩)
      ⟨0, min_le_right _ _, le_max_right _ _⟩ hAc.isClosedEmbedding_subtypeVal
  have hgA : ∀ y, R + 1 ≤ dist x0 y → g y = f y := fun y hy => congrFun hgf ⟨y, hy⟩
  have hout : ∀ y, y ∉ Metric.closedBall x0 (R + 1) → R + 1 ≤ dist x0 y := by
    intro y hy
    rw [Metric.mem_closedBall, dist_comm] at hy
    exact le_of_lt (not_le.mp hy)
  refine Set.mem_add.mpr ⟨g, ⟨g.continuous, ?_, Metric.closedBall x0 (R + 1),
    isCompact_closedBall x0 (R + 1), ?_⟩, fun x => f x - g x,
    ⟨Metric.closedBall x0 (R + 1), isCompact_closedBall x0 (R + 1), ?_⟩, ?_⟩
  · exact (Metric.isBounded_Icc _ _).subset (Set.range_subset_iff.mpr hgt)
  · refine hSfin.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hgA y (hout y hy)]
    exact hfar y (hout y hy)
  · intro x hx
    show f x - g x = 0
    rw [hgA x (hout x hx)]
    exact sub_self _
  · funext x
    show g x + (f x - g x) = f x
    ring

theorem main' : ∀ {X : Type*} [MetricSpace X] [ProperSpace X],
    (∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
        γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y) →
    Bf X = Cf X + Bc X ∧
      Cc X = Bc X ∩ Cd X ∧
      Cc X = Bc X ∩ Cf X ∧
      Cc X = Bc X ∩ {f | Continuous f} := by
  intro X _ _ hgeo
  refine ⟨Set.ext fun f => ⟨sum_of_bf hgeo, ?_⟩, Set.ext fun f => ⟨?_, ?_⟩,
    Set.ext fun f => ⟨?_, ?_⟩, Set.ext fun f => ⟨?_, ?_⟩⟩
  · intro hf
    obtain ⟨g, hg, h, hh, rfl⟩ := Set.mem_add.mp hf
    exact bf_of_sum hg hh
  · rintro ⟨hc, K, hK, h0⟩
    exact ⟨⟨K, hK, h0⟩, hc, K, hK, IsLocallyConstant.of_constant _
      (fun x y => by show f x.val = f y.val; rw [h0 _ x.2, h0 _ y.2])⟩
  · rintro ⟨⟨K, hK, h0⟩, hc, -⟩
    exact ⟨hc, K, hK, h0⟩
  · rintro ⟨hc, K, hK, h0⟩
    refine ⟨⟨K, hK, h0⟩, hc, ?_, K, hK, ?_⟩
    · refine ((hK.image hc).isBounded.union (Bornology.isBounded_singleton (x := (0 : ℝ)))).subset ?_
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ K
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (h0 x hx)
    · exact (Set.finite_singleton (0 : ℝ)).subset (by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx)
  · rintro ⟨⟨K, hK, h0⟩, hc, -⟩
    exact ⟨hc, K, hK, h0⟩
  · rintro ⟨hc, K, hK, h0⟩
    exact ⟨⟨K, hK, h0⟩, hc⟩
  · rintro ⟨⟨K, hK, h0⟩, hc⟩
    exact ⟨hc, K, hK, h0⟩

end OMA.MO417087

theorem OMA.solution : type_of% @OMA.S_mo_417087.main := by
  exact OMA.MO417087.main'
