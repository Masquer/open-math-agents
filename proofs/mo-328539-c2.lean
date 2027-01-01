import OMAStatements.S_mo_328539_c2
import Mathlib

namespace Pf328539
open OMA.S_mo_328539_c2

private lemma bd_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (c : Sing (n + 1) X →₀ ℤ) : bd Y n (push f (n + 1) c) = push f n (bd X n c) := by
  have : (bd Y n).comp (push f (n + 1)) = (push f n).comp (bd X n) := by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, bd, push, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    rfl
  exact LinearMap.congr_fun this c

private lemma ev_inc (M : Type) [TopologicalSpace M] (n : ℕ) (c : Sing n M →₀ ℤ) :
    push (ev M) n (push (inc M) n c) = c := by
  simp only [push, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_id

/-- `B` is the set of chains supported on simplices not inside `M`. -/
private lemma B_eq (M : Type) [TopologicalSpace M] (n : ℕ) :
    B M n = Finsupp.supported ℤ ℤ {σ : Sing n C(Circle, M) | ¬ Set.range σ ⊆ Set.range (inc M)} := by
  rw [Finsupp.supported_eq_span_single, B]
  congr 1
  ext c
  simp [eq_comm]

private lemma A_eq (M : Type) [TopologicalSpace M] (n : ℕ) :
    A M n = Finsupp.supported ℤ ℤ {σ : Sing n C(Circle, M) | Set.range σ ⊆ Set.range (inc M)} := by
  have h := Finsupp.lmapDomain_supported ℤ ℤ (fun σ : Sing n M => (inc M).comp σ) Set.univ
  rw [Finsupp.supported_univ, Submodule.map_top] at h
  rw [A, push, h]
  congr 1
  ext σ
  simp only [Set.image_univ, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨τ, rfl⟩ _ ⟨p, rfl⟩
    exact ⟨τ p, rfl⟩
  · intro h
    refine ⟨(ev M).comp σ, ContinuousMap.ext fun p => ?_⟩
    obtain ⟨x, hx⟩ := h ⟨p, rfl⟩
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← hx]
    rfl

/-- If all paths in `M` are constant, every loop is constant. -/
private lemma loop_const {M : Type} [TopologicalSpace M]
    (h : ∀ (p : C(unitInterval, M)) (s t : unitInterval), p s = p t) (γ : C(Circle, M)) :
    γ ∈ Set.range (inc M) := by
  refine ⟨γ 1, ContinuousMap.ext fun z => ?_⟩
  have := h ⟨fun u => γ (Circle.exp (u * Complex.arg z)), by fun_prop⟩ 0 1
  simpa [inc] using this

/-- A non-constant path in `M` gives a one-simplex in `LM` from a constant loop to a non-constant one. -/
private lemma exists_simplex {M : Type} [TopologicalSpace M] (p : C(unitInterval, M)) (s t : unitInterval)
    (hst : p s ≠ p t) : ∃ σ : Sing 1 C(Circle, M), ¬ Set.range (face σ 0) ⊆ Set.range (inc M) ∧
      Set.range (face σ 1) ⊆ Set.range (inc M) := by
  let P : ℝ → M := fun x => p (Set.projIcc 0 1 zero_le_one x)
  have hP : Continuous P := p.continuous.comp continuous_projIcc
  have hPs : ∀ u : unitInterval, P u = p u := fun u => by simp [P]
  let F : C(stdSimplex ℝ (Fin 2) × Circle, M) :=
    ⟨fun w => P (s + (w.1 1) * ((1 - (w.2 : ℂ).re) / 2) * (t - s)), by
      refine hP.comp ?_
      have h1 : Continuous fun w : stdSimplex ℝ (Fin 2) × Circle => w.1 1 :=
        (continuous_apply (1 : Fin 2)).comp (continuous_subtype_val.comp continuous_fst)
      fun_prop⟩
  have v0 : ∀ w : stdSimplex ℝ (Fin 1), (stdSimplex.map (Fin.succAbove (0 : Fin 2)) w) 1 = 1 := by
    intro w
    simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    decide
  have v1 : ∀ w : stdSimplex ℝ (Fin 1), (stdSimplex.map (Fin.succAbove (1 : Fin 2)) w) 1 = 0 := by
    intro w
    simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine ⟨F.curry, fun h => ?_, ?_⟩
  · obtain ⟨w⟩ : Nonempty (stdSimplex ℝ (Fin 1)) := inferInstance
    obtain ⟨x, hx⟩ := h ⟨w, rfl⟩
    have e : ∀ z : Circle, x = P (s + 1 * ((1 - (z : ℂ).re) / 2) * (t - s)) := fun z => by
      have := DFunLike.congr_fun hx z
      change x = P (s + (stdSimplex.map (Fin.succAbove (0 : Fin 2)) w) 1 * ((1 - (z : ℂ).re) / 2) * (t - s)) at this
      rwa [v0 w] at this
    have e1 := e 1
    have e2 := e (-1)
    norm_num at e1 e2
    rw [hPs] at e1 e2
    exact hst (e1.symm.trans e2)
  · rintro _ ⟨w, rfl⟩
    refine ⟨P s, ContinuousMap.ext fun z => ?_⟩
    change P s = P (s + (stdSimplex.map (Fin.succAbove (1 : Fin 2)) w) 1 * ((1 - (z : ℂ).re) / 2) * (t - s))
    rw [v1 w]; simp

end Pf328539

open OMA.S_mo_328539_c2 Pf328539 in
theorem OMA.solution : type_of% @OMA.S_mo_328539_c2.main := by
  intro M _
  refine ⟨fun n => ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun n => ?_, fun h p s t => ?_, fun h n => ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨c, rfl⟩ hc
    have : push (ev M) n (push (inc M) n c) = 0 := hc
    rw [ev_inc] at this
    rw [this, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro c _
    refine Submodule.mem_sup.2 ⟨_, ⟨push (ev M) n c, rfl⟩, c - push (inc M) n (push (ev M) n c), ?_, by abel⟩
    change push (ev M) n _ = 0
    rw [map_sub, ev_inc, sub_self]
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨bd M n c, (bd_push _ _ _).symm⟩
  · rintro _ ⟨c, hc, rfl⟩
    have hc' : push (ev M) (n + 1) c = 0 := hc
    change push (ev M) n _ = 0
    rw [← bd_push, hc', map_zero]
  · rw [A_eq, B_eq]
    exact ⟨Finsupp.disjoint_supported_supported disjoint_compl_right,
      Finsupp.codisjoint_supported_supported (codisjoint_iff.2 (Set.union_compl_self _))⟩
  · by_contra hst
    obtain ⟨σ, h0, h1⟩ := exists_simplex p s t hst
    have hσ : ¬ Set.range σ ⊆ Set.range (inc M) := fun hh => h0 (by
      rintro _ ⟨w, rfl⟩
      exact hh ⟨_, rfl⟩)
    have hm := h 0 ⟨Finsupp.single σ 1, Submodule.subset_span ⟨σ, hσ, rfl⟩, rfl⟩
    rw [B_eq, Finsupp.mem_supported'] at hm
    have h2 := hm (face σ 1) (by simpa using h1)
    have hne : face σ 0 ≠ face σ 1 := fun e => h0 (e ▸ h1)
    simp [bd, Fin.sum_univ_two, hne] at h2
  · have : B M (n + 1) = ⊥ := by
      rw [B, Submodule.span_eq_bot]
      rintro _ ⟨σ, hσ, rfl⟩
      exact absurd (fun γ _ => loop_const h γ) hσ
    rw [this]
    simp
