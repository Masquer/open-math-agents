import OMAStatements.S_mo_417438_c2
import Mathlib

namespace W417438
open OMA.S_mo_417438_c2 MeasureTheory Filter Topology

/-- the sequence supported at `n` -/
noncomputable def e (n : ℤ) : ZeroAtInftyContinuousMap ℤ ℂ where
  toFun := (Pi.single n 1 : ℤ → ℂ)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    have : ({n} : Set ℤ)ᶜ ∈ cofinite := (Set.finite_singleton n).compl_mem_cofinite
    filter_upwards [this] with m hm
    exact (Pi.single_eq_of_ne (M := fun _ : ℤ => ℂ) hm 1).symm

lemma e_apply (n m : ℤ) : e n m = if m = n then 1 else 0 := by
  change (Pi.single n 1 : ℤ → ℂ) m = _
  rw [Pi.single_apply]

lemma polishC0 : PolishSpace (ZeroAtInftyContinuousMap ℤ ℂ) := by
  let g : ℕ × (ℤ → ℂ) → ZeroAtInftyContinuousMap ℤ ℂ :=
    fun p => ∑ n ∈ Finset.Icc (-(p.1 : ℤ)) p.1, p.2 n • e n
  have hg : Continuous g := by
    rw [continuous_prod_of_discrete_left]
    intro N
    simp only [g]
    fun_prop
  have hga : ∀ p m, g p m = if m ∈ Finset.Icc (-(p.1 : ℤ)) p.1 then p.2 m else 0 := by
    intro p m
    have : g p m = ∑ n ∈ Finset.Icc (-(p.1 : ℤ)) p.1, p.2 n * e n m := by
      let ev : ZeroAtInftyContinuousMap ℤ ℂ →+ ℂ :=
        { toFun := fun f => f m, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact map_sum ev _ _
    rw [this]
    simp [e_apply]
  have hd : DenseRange g := by
    rw [Metric.denseRange_iff]
    intro f r hr
    have hf := f.zero_at_infty'
    rw [cocompact_eq_cofinite, Metric.tendsto_nhds] at hf
    have hfin := hf (r / 2) (half_pos hr)
    rw [eventually_cofinite] at hfin
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m : ℤ, ¬ dist (f m) 0 < r / 2 → m ∈ Finset.Icc (-(N : ℤ)) N := by
      refine ⟨hfin.toFinset.sup Int.natAbs, fun m hm => ?_⟩
      have := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.2 hm)
      rw [Finset.mem_Icc]
      omega
    refine ⟨(N, f), ?_⟩
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hr).le).2 fun m => ?_) (half_lt_self hr)
    change dist (f m) (g (N, f) m) ≤ r / 2
    rw [hga]
    split_ifs with h
    · simpa using (half_pos hr).le
    · by_contra h2
      exact h (hN m (fun h3 => h2 h3.le))
  have : TopologicalSpace.SeparableSpace (ZeroAtInftyContinuousMap ℤ ℂ) := hd.separableSpace hg
  have : SecondCountableTopology (ZeroAtInftyContinuousMap ℤ ℂ) :=
    UniformSpace.secondCountable_of_separable _
  infer_instance

variable {T : ℝ} [Fact (0 < T)]

lemma contPS (N : ℕ) : Continuous (fun p : (ℤ → ℂ) × AddCircle T => partialSum p.1 p.2 N) := by
  unfold partialSum
  fun_prop

/-- complement of `∀ y, B (x, y)` for a Borel set `B` is a projection -/
lemma proj {X Y : Type} [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace (X × Y)] [BorelSpace (X × Y)] {B : Set (X × Y)} (hB : MeasurableSet B) :
    Coanalytic {x | ∀ y, (x, y) ∈ B} := by
  have h := hB.compl.analyticSet.image_of_continuous (continuous_fst)
  unfold Coanalytic
  convert h using 1
  ext x
  simp

lemma conv : Coanalytic {c : ℤ → ℂ | ConvergesEverywhere T c} := by
  borelize ((ℤ → ℂ) × AddCircle T)
  have hB : MeasurableSet {p : (ℤ → ℂ) × AddCircle T | ∃ l, Tendsto (fun N => partialSum p.1 p.2 N) atTop (𝓝 l)} :=
    measurableSet_exists_tendsto (fun N => (contPS N).measurable)
  exact proj hB

lemma pull {X : Type} [TopologicalSpace X] [PolishSpace X] {u : X → ℤ → ℂ} (hu : Continuous u) :
    Coanalytic {a | ConvergesEverywhere T (u a)} :=
  AnalyticSet.preimage (conv (T := T)) hu

lemma expan : Coanalytic {q : C(AddCircle T, ℂ) × (ℤ → ℂ) |
    ∀ x : AddCircle T, Tendsto (partialSum q.2 x) atTop (𝓝 (q.1 x))} := by
  borelize ((C(AddCircle T, ℂ) × (ℤ → ℂ)) × AddCircle T)
  have hB : MeasurableSet {p : (C(AddCircle T, ℂ) × (ℤ → ℂ)) × AddCircle T |
      Tendsto (fun N => partialSum p.1.2 p.2 N) atTop (𝓝 (p.1.1 p.2))} := by
    refine measurableSet_tendsto_fun (fun N => ?_) ?_
    · exact ((contPS N).comp (f := fun p : (C(AddCircle T, ℂ) × (ℤ → ℂ)) × AddCircle T => (p.1.2, p.2))
        (by fun_prop)).measurable
    · exact Continuous.measurable (by fun_prop)
  exact proj hB

lemma contFC : Continuous (fun f : Lp ℂ 2 (@AddCircle.haarAddCircle T _) => fourierCoeff f) := by
  refine continuous_pi fun n => ?_
  simp_rw [← fourierBasis_repr]
  have h1 : Continuous (fun f : Lp ℂ 2 (@AddCircle.haarAddCircle T _) => fourierBasis.repr f) :=
    fourierBasis.repr.continuous
  exact ((continuous_apply n).comp (lp.uniformContinuous_coe.continuous)).comp h1

end W417438

open W417438 OMA.S_mo_417438_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_417438_c2.main := by
  intro T _
  have := polishC0
  have h2 : PolishSpace (Lp ℂ 2 (@AddCircle.haarAddCircle T _)) := by
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
    infer_instance
  refine ⟨⟨this, inferInstance, h2⟩, ?_, ⟨_, expan, ?_⟩, pull contFC⟩
  · refine pull (u := fun c : ZeroAtInftyContinuousMap ℤ ℂ => (c : ℤ → ℂ)) (continuous_pi fun n => ?_)
    have : LipschitzWith 1 (fun c : ZeroAtInftyContinuousMap ℤ ℂ => c n) :=
      LipschitzWith.mk_one fun f g => by
        rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) n
    exact this.continuous
  · ext f
    simp [HasExpansion]
