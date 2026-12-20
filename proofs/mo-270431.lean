import OMAStatements.S_mo_270431
import Mathlib

namespace OMA.MO270431

open OMA.S_mo_270431

open OMA.S_mo_270431

open TopologicalSpace
open scoped Distributions
open OMA.S_mo_270431
theorem main' : 
    ∀ {D : Type} [Ring D] (Ω : Opens ℝ) [Module D (Kern Ω)]
    (P : D) (δ : Kern Ω), Diagonal δ →
    (∀ G : Kern Ω, Green P G ↔ ∃! r, Retracts P δ G r) ∧
    (∀ G : Kern Ω, Green P G → ∀ H : Kern Ω,
      Green P H ↔ ∃! f : (D ⧸ Cyclic P) →ₗ[D] Kern Ω,
        H = G + f ((Cyclic P).mkQ 1))
    := by
  intro D _ Ω _ P δ hδ
  have hG : ∀ G : Kern Ω, Green P G ↔ P • G = δ := by
    intro G
    constructor
    · intro h
      exact DFunLike.ext _ _ (fun f => DFunLike.ext _ _ (fun g => (h f g).trans (hδ f g).symm))
    · intro h f g
      rw [h]
      exact hδ f g
  have hval : ∀ (G : Kern Ω) (r : ((Kern Ω × D) ⧸ Rel P δ) →ₗ[D] Kern Ω), Retracts P δ G r → ∀ (u : Kern Ω) (d : D), r ((Rel P δ).mkQ (u, d)) = u + d • G := by
    intro G r hr u d
    obtain ⟨h1, h2⟩ := hr
    have e : ((u, d) : Kern Ω × D) = (u, 0) + d • ((0 : Kern Ω), (1 : D)) := Prod.ext (by simp) (by simp)
    rw [e, map_add, map_smul, map_add, map_smul, h1, h2]
  refine ⟨fun G => ?_, fun G hGr H => ?_⟩
  · rw [hG]
    constructor
    · intro h
      have hker : Rel P δ ≤ LinearMap.ker (LinearMap.coprod LinearMap.id (LinearMap.toSpanSingleton D (Kern Ω) G)) := by
        refine Submodule.span_le.mpr ?_
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        show (LinearMap.id : Kern Ω →ₗ[D] Kern Ω) δ + (LinearMap.toSpanSingleton D (Kern Ω) G) (-P) = 0
        rw [LinearMap.id_apply, LinearMap.toSpanSingleton_apply, neg_smul, h]
        abel
      refine ⟨(Rel P δ).liftQ _ hker, ⟨fun u => ?_, ?_⟩, fun r2 hr2 => ?_⟩
      · rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
        show (LinearMap.id : Kern Ω →ₗ[D] Kern Ω) u + (LinearMap.toSpanSingleton D (Kern Ω) G) 0 = u
        rw [LinearMap.id_apply, map_zero, add_zero]
      · rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
        show (LinearMap.id : Kern Ω →ₗ[D] Kern Ω) 0 + (LinearMap.toSpanSingleton D (Kern Ω) G) 1 = G
        rw [LinearMap.id_apply, LinearMap.toSpanSingleton_apply, one_smul, zero_add]
      · apply Submodule.linearMap_qext
        apply LinearMap.ext
        rintro ⟨u, d⟩
        show r2 ((Rel P δ).mkQ (u, d)) = ((Rel P δ).liftQ _ hker) ((Rel P δ).mkQ (u, d))
        rw [hval G r2 hr2 u d, Submodule.mkQ_apply, Submodule.liftQ_apply]
        show u + d • G = (LinearMap.id : Kern Ω →ₗ[D] Kern Ω) u + (LinearMap.toSpanSingleton D (Kern Ω) G) d
        rw [LinearMap.id_apply, LinearMap.toSpanSingleton_apply]
    · rintro ⟨r, hr, -⟩
      have h0 : (Rel P δ).mkQ (δ, -P) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span (Set.mem_singleton _)
      have h1 := hval G r hr δ (-P)
      rw [h0, map_zero, neg_smul] at h1
      have h2 : δ - P • G = 0 := by
        rw [sub_eq_add_neg]
        exact h1.symm
      exact (sub_eq_zero.mp h2).symm
  · rw [hG] at hGr
    rw [hG]
    have hf1 : ∀ (f : (D ⧸ Cyclic P) →ₗ[D] Kern Ω) (d : D), f ((Cyclic P).mkQ d) = d • f ((Cyclic P).mkQ 1) := by
      intro f d
      have e1 : (Cyclic P).mkQ d = d • (Cyclic P).mkQ 1 := by
        have e0 := map_smul (Cyclic P).mkQ d (1 : D)
        rw [smul_eq_mul, mul_one] at e0
        exact e0
      rw [e1, map_smul]
    have hP0 : (Cyclic P).mkQ P = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Set.mem_singleton _)
    constructor
    · intro h
      have hk : P • (H - G) = 0 := by rw [smul_sub, h, hGr, sub_self]
      have hker : Cyclic P ≤ LinearMap.ker (LinearMap.toSpanSingleton D (Kern Ω) (H - G)) := by
        refine Submodule.span_le.mpr ?_
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        show (LinearMap.toSpanSingleton D (Kern Ω) (H - G)) P = 0
        rw [LinearMap.toSpanSingleton_apply]
        exact hk
      refine ⟨(Cyclic P).liftQ _ hker, ?_, fun f2 hf2 => ?_⟩
      · show H = G + ((Cyclic P).liftQ _ hker) ((Cyclic P).mkQ 1)
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
        abel
      · apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro d
        show f2 ((Cyclic P).mkQ d) = ((Cyclic P).liftQ _ hker) ((Cyclic P).mkQ d)
        have e : f2 ((Cyclic P).mkQ 1) = H - G := by
          have hf2b : H = G + f2 ((Cyclic P).mkQ 1) := hf2
          rw [hf2b]
          abel
        rw [hf1 f2 d, e, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
    · rintro ⟨f, hf, -⟩
      have hf0 : P • f ((Cyclic P).mkQ 1) = 0 := by
        rw [← hf1 f P, hP0, map_zero]
      have hfb : H = G + f ((Cyclic P).mkQ 1) := hf
      rw [hfb, smul_add, hGr, hf0, add_zero]

end OMA.MO270431

theorem OMA.solution : type_of% @OMA.S_mo_270431.main := by
  exact OMA.MO270431.main'
