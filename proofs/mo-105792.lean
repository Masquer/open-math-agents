import OMAStatements.S_mo_105792
import Mathlib

namespace OMA.MO105792

open OMA.S_mo_105792

open OMA.S_mo_105792

open Filter Topology

noncomputable def bv (i : ℕ ⊕ ℕ) : H := lp.single 2 i (1 : ℂ)

theorem ipl (i : ℕ ⊕ ℕ) (u : H) : inner ℂ (bv i) u = u i := by
  simp [bv, lp.inner_single_left]

theorem ipr (i : ℕ ⊕ ℕ) (u : H) : inner ℂ u (bv i) = (starRingEnd ℂ) (u i) := by
  simp [bv, lp.inner_single_right]

theorem bv_self (i : ℕ ⊕ ℕ) : (bv i) i = 1 := lp.single_apply_self 2 i 1

theorem bv_inl_inr (k n : ℕ) : (bv (Sum.inl k)) (Sum.inr n) = 0 :=
  lp.single_apply_ne 2 _ _ (by simp)

theorem bv_inr_inl (n k : ℕ) : (bv (Sum.inr n)) (Sum.inl k) = 0 :=
  lp.single_apply_ne 2 _ _ (by simp)

theorem bv_inl_ne {j k : ℕ} (h : k ≠ j) : (bv (Sum.inl j)) (Sum.inl k) = 0 :=
  lp.single_apply_ne 2 _ _ (by simpa using h)

noncomputable def w (k : ℕ) : ℝ := (k : ℝ) * 4 ^ k

theorem w_nonneg (k : ℕ) : 0 ≤ w k := by unfold w; positivity

noncomputable def A (n : ℕ) : H →L[ℂ] H :=
  ((w (Nat.unpair n).1 : ℝ) : ℂ) •
    ((innerSL ℂ (bv (Sum.inl (Nat.unpair n).1))).smulRight (bv (Sum.inr n)) +
     (innerSL ℂ (bv (Sum.inr n))).smulRight (bv (Sum.inl (Nat.unpair n).1)))

theorem A_apply (n : ℕ) (u : H) :
    A n u = ((w (Nat.unpair n).1 : ℝ) : ℂ) •
      (u (Sum.inl (Nat.unpair n).1) • bv (Sum.inr n) +
        u (Sum.inr n) • bv (Sum.inl (Nat.unpair n).1)) := by
  have h : A n u = ((w (Nat.unpair n).1 : ℝ) : ℂ) •
      (inner ℂ (bv (Sum.inl (Nat.unpair n).1)) u • bv (Sum.inr n) +
        inner ℂ (bv (Sum.inr n)) u • bv (Sum.inl (Nat.unpair n).1)) := rfl
  rw [h, ipl, ipl]

theorem A_symm (n : ℕ) : (A n).toLinearMap.IsSymmetric := by
  intro u v
  show inner ℂ (A n u) v = inner ℂ u (A n v)
  rw [A_apply, A_apply]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, ipl, ipr,
    Complex.conj_ofReal]
  ring

theorem pair_inj : Function.Injective ((topDualPairing ℂ H).flip) := by
  intro x y hxy
  have h1 : (innerSL ℂ (x - y)) x = (innerSL ℂ (x - y)) y :=
    LinearMap.congr_fun hxy (innerSL ℂ (x - y))
  rw [innerSL_apply_apply, innerSL_apply_apply] at h1
  have h2 : inner ℂ (x - y) (x - y) = 0 := by rw [inner_sub_right, h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)

theorem wk (v : ℕ → H) (y : H) :
    Tendsto (fun n => toWeakSpace ℂ H (v n)) atTop (𝓝 (toWeakSpace ℂ H y)) ↔
      ∀ φ : H, Tendsto (fun n => inner ℂ φ (v n)) atTop (𝓝 (inner ℂ φ y)) := by
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ pair_inj).trans ?_
  constructor
  · intro h φ
    exact h (innerSL ℂ φ)
  · intro h l
    have h1 := h ((InnerProductSpace.toDual ℂ H).symm l)
    simp only [InnerProductSpace.toDual_symm_apply] at h1
    exact h1

theorem bdd_of_weak (v : ℕ → H) (y : H)
    (h : ∀ φ : H, Tendsto (fun n => inner ℂ φ (v n)) atTop (𝓝 (inner ℂ φ y))) :
    ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C := by
  have key : ∀ φ : H, ∃ C, ∀ n, ‖(innerSL ℂ (v n)) φ‖ ≤ C := by
    intro φ
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (h φ)).exists_norm_le
    refine ⟨C, fun n => ?_⟩
    have h1 := hC _ ⟨n, rfl⟩
    rw [innerSL_apply_apply, norm_inner_symm]
    exact h1
  obtain ⟨C, hC⟩ := banach_steinhaus key
  refine ⟨C, fun n => ?_⟩
  have h1 := hC n
  rwa [innerSL_apply_norm] at h1

theorem coord_tendsto (φ : H) : Tendsto (fun n => φ (Sum.inr n)) atTop (𝓝 0) := by
  have hs : Summable (fun i => ‖φ i‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp φ).summable (by norm_num)
  have h0 := (hs.comp_injective Sum.inr_injective).tendsto_atTop_zero
  have h1 : Tendsto (fun n => Real.sqrt (‖φ (Sum.inr n)‖ ^ (2 : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h0
  have h2 : ∀ n, Real.sqrt (‖φ (Sum.inr n)‖ ^ (2 : ℝ)) = ‖φ (Sum.inr n)‖ := fun n => by
    rw [Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
  simp only [h2, Real.sqrt_zero] at h1
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h1

theorem fn_weak (φ : H) : Tendsto (fun n => inner ℂ φ (bv (Sum.inr n))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (coord_tendsto φ).norm
  simpa [ipr] using h

def D : Submodule ℂ H where
  carrier := {x | ∃ C : ℝ, ∀ k : ℕ, w k * ‖x (Sum.inl k)‖ ≤ C}
  add_mem' := by
    rintro x y ⟨C1, h1⟩ ⟨C2, h2⟩
    refine ⟨C1 + C2, fun k => ?_⟩
    have h3 : ‖(x + y) (Sum.inl k)‖ ≤ ‖x (Sum.inl k)‖ + ‖y (Sum.inl k)‖ := by
      rw [lp.coeFn_add, Pi.add_apply]; exact norm_add_le _ _
    calc w k * ‖(x + y) (Sum.inl k)‖ ≤ w k * (‖x (Sum.inl k)‖ + ‖y (Sum.inl k)‖) :=
          mul_le_mul_of_nonneg_left h3 (w_nonneg k)
      _ = w k * ‖x (Sum.inl k)‖ + w k * ‖y (Sum.inl k)‖ := by ring
      _ ≤ C1 + C2 := add_le_add (h1 k) (h2 k)
  zero_mem' := ⟨0, fun k => by simp⟩
  smul_mem' := by
    rintro c x ⟨C, h⟩
    refine ⟨‖c‖ * C, fun k => ?_⟩
    have h3 : ‖(c • x) (Sum.inl k)‖ = ‖c‖ * ‖x (Sum.inl k)‖ := by
      rw [lp.coeFn_smul, Pi.smul_apply]; exact norm_smul _ _
    rw [h3]
    calc w k * (‖c‖ * ‖x (Sum.inl k)‖) = ‖c‖ * (w k * ‖x (Sum.inl k)‖) := by ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (h k) (norm_nonneg c)

theorem mem_D (x : H) : x ∈ D ↔ ∃ C : ℝ, ∀ k : ℕ, w k * ‖x (Sum.inl k)‖ ≤ C := Iff.rfl

noncomputable def B : H →ₗ.[ℂ] H := ⟨D, 0⟩

theorem mem_graph (p : H × H) : p ∈ B.graph ↔ p.1 ∈ D ∧ p.2 = 0 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, h1, h2⟩
    refine ⟨h1 ▸ y.2, ?_⟩
    have h3 : B y = 0 := rfl
    rw [← h2, h3]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨p.1, h1⟩, rfl, ?_⟩
    rw [h2]; rfl

theorem single_mem (i : ℕ ⊕ ℕ) : bv i ∈ D := by
  rcases i with j | j
  · refine ⟨w j, fun k => ?_⟩
    by_cases h : k = j
    · subst h; rw [bv_self, norm_one, mul_one]
    · rw [bv_inl_ne h, norm_zero, mul_zero]; exact w_nonneg j
  · refine ⟨0, fun k => ?_⟩
    rw [bv_inr_inl, norm_zero, mul_zero]

theorem D_dense : Dense (D : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  ext i
  have h := Submodule.inner_right_of_mem_orthogonal (single_mem i) hx
  rw [ipl] at h
  simpa using h

noncomputable def g0 : ℕ ⊕ ℕ → ℂ := Sum.elim (fun k : ℕ => ((1 : ℂ) / 2) ^ k) (fun _ => 0)

theorem g0_inl (k : ℕ) : ‖g0 (Sum.inl k)‖ = (1 / 2 : ℝ) ^ k := by simp [g0]

theorem g0_mem : Memℓp g0 2 := by
  apply memℓp_gen
  refine (Sum.inl_injective.summable_iff ?_).mp ?_
  · intro i hi
    rcases i with k | k
    · exact absurd ⟨k, rfl⟩ hi
    · simp [g0]
  · have h : ∀ k : ℕ, ((fun i => ‖g0 i‖ ^ (2 : ENNReal).toReal) ∘ Sum.inl) k = (1 / 4 : ℝ) ^ k := by
      intro k
      show ‖g0 (Sum.inl k)‖ ^ (2 : ENNReal).toReal = (1 / 4 : ℝ) ^ k
      rw [g0_inl, ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
      norm_num
    exact (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).congr (fun k => (h k).symm)

theorem x0_not_mem : (⟨g0, g0_mem⟩ : H) ∉ D := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have h1 := hC k
  have h2 : ‖(⟨g0, g0_mem⟩ : H) (Sum.inl k)‖ = (1 / 2 : ℝ) ^ k := g0_inl k
  rw [h2] at h1
  have h3 : w k * (1 / 2 : ℝ) ^ k = (k : ℝ) * 2 ^ k := by
    unfold w
    rw [mul_assoc, ← mul_pow]; norm_num
  have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h5 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg h5 (sub_nonneg.mpr h4)]

theorem zero_of (u : ℕ → H) (y : H)
    (hA : ∀ φ : H, Tendsto (fun n => inner ℂ φ (A n (u n))) atTop (𝓝 (inner ℂ φ y))) : y = 0 := by
  have h1 : ∃ᶠ n in atTop, (fun n => inner ℂ y (A n (u n))) n = (fun _ => (0 : ℂ)) n := by
    refine Filter.frequently_atTop.mpr (fun N => ⟨Nat.pair 0 N, Nat.right_le_pair 0 N, ?_⟩)
    simp [A_apply, Nat.unpair_pair, w]
  have h2 := tendsto_nhds_unique_of_frequently_eq (hA y) tendsto_const_nhds h1
  exact inner_self_eq_zero.mp h2

theorem dom_of (u : ℕ → H) (x y : H)
    (hu : ∀ φ : H, Tendsto (fun n => inner ℂ φ (u n)) atTop (𝓝 (inner ℂ φ x)))
    (hA : ∀ φ : H, Tendsto (fun n => inner ℂ φ (A n (u n))) atTop (𝓝 (inner ℂ φ y))) :
    x ∈ D := by
  obtain ⟨C, hC⟩ := bdd_of_weak _ y hA
  refine ⟨C, fun k => ?_⟩
  have hsub : Tendsto (fun m => Nat.pair k m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.right_le_pair k m) tendsto_id
  have h1 : Tendsto (fun m => (u (Nat.pair k m)) (Sum.inl k)) atTop (𝓝 (x (Sum.inl k))) := by
    have h0 := (hu (bv (Sum.inl k))).comp hsub
    simpa [ipl, Function.comp_def] using h0
  have h2 : ∀ m, w k * ‖(u (Nat.pair k m)) (Sum.inl k)‖ ≤ C := by
    intro m
    have h3 := hC (Nat.pair k m)
    have h4 : ‖(A (Nat.pair k m) (u (Nat.pair k m))) (Sum.inr (Nat.pair k m))‖ ≤
        ‖A (Nat.pair k m) (u (Nat.pair k m))‖ := lp.norm_apply_le_norm (by norm_num) _ _
    have h5 : (A (Nat.pair k m) (u (Nat.pair k m))) (Sum.inr (Nat.pair k m)) =
        ((w k : ℝ) : ℂ) * (u (Nat.pair k m)) (Sum.inl k) := by
      rw [A_apply, Nat.unpair_pair]
      dsimp only
      simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, bv_self, bv_inl_inr,
        smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_nonneg k)] at h4
    exact h4.trans h3
  exact le_of_tendsto' ((h1.norm).const_mul (w k)) h2

theorem graph_of (x : H) (hx : x ∈ D) : (x, (0 : H)) ∈ weakGraph A := by
  obtain ⟨C, hC⟩ := hx
  refine ⟨fun n => x - x (Sum.inr n) • bv (Sum.inr n), ?_, ?_⟩
  · rw [wk]
    intro φ
    have h1 := (coord_tendsto x).mul (fn_weak φ)
    have h2 := (tendsto_const_nhds (x := inner ℂ φ x)).sub h1
    simpa [inner_sub_right, inner_smul_right] using h2
  · rw [wk]
    intro φ
    have hA : ∀ n, A n (x - x (Sum.inr n) • bv (Sum.inr n)) =
        (((w (Nat.unpair n).1 : ℝ) : ℂ) * x (Sum.inl (Nat.unpair n).1)) • bv (Sum.inr n) := by
      intro n
      rw [A_apply]
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, bv_self, bv_inr_inl,
        smul_eq_mul, mul_one, mul_zero, sub_zero, sub_self, zero_smul, add_zero, smul_smul]
    simp only [inner_zero_right]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using ((fn_weak φ).norm).const_mul C)
    rw [hA, inner_smul_right, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (w_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem main' : ∃ (A : ℕ → H →L[ℂ] H) (B : H →ₗ.[ℂ] H),
    (∀ n, (A n).toLinearMap.IsSymmetric) ∧ Dense (B.domain : Set H) ∧
    weakGraph A = (B.graph : Set (H × H)) ∧ ¬ IsClosed (B.graph : Set (H × H)) := by
  refine ⟨A, B, A_symm, D_dense, ?_, ?_⟩
  · ext p
    rw [SetLike.mem_coe, mem_graph]
    constructor
    · rintro ⟨u, hu, hAu⟩
      rw [wk] at hu hAu
      exact ⟨dom_of u p.1 p.2 hu hAu, zero_of u p.2 hAu⟩
    · rintro ⟨hD, h0⟩
      have h1 := graph_of p.1 hD
      rw [← h0] at h1
      exact h1
  · intro hcl
    have hcont : Continuous (fun x : H => ((x, 0) : H × H)) :=
      Continuous.prodMk continuous_id continuous_const
    have hpre : IsClosed ((fun x : H => ((x, 0) : H × H)) ⁻¹' (B.graph : Set (H × H))) :=
      hcl.preimage hcont
    have heq : ((fun x : H => ((x, 0) : H × H)) ⁻¹' (B.graph : Set (H × H))) = (D : Set H) := by
      ext x
      constructor
      · intro hx
        exact ((mem_graph (x, (0 : H))).mp hx).1
      · intro hx
        exact (mem_graph (x, (0 : H))).mpr ⟨hx, rfl⟩
    rw [heq] at hpre
    have huniv : (D : Set H) = Set.univ := by
      rw [← hpre.closure_eq]; exact D_dense.closure_eq
    have hmem : (⟨g0, g0_mem⟩ : H) ∈ (D : Set H) := by rw [huniv]; trivial
    exact x0_not_mem hmem

end OMA.MO105792

theorem OMA.solution : type_of% @OMA.S_mo_105792.main := by
  exact OMA.MO105792.main'
