import OMAStatements.S_mo_407935_c2
import Mathlib

open AlgebraicGeometry CategoryTheory Limits

namespace MO407935Aux

lemma fieldPart (k K : Type) [Field k] [Field K] [Algebra k K] :
    (∃ s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of K),
      s ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = 𝟙 _) ↔
      Function.Surjective (algebraMap k K) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    rw [← Spec.map_comp, Spec.map_eq_id] at hs
    have hφ : ∀ x : k, φ.hom (algebraMap k K x) = x := by
      intro x
      have := congrArg (fun f => f.hom x) hs
      simpa using this
    intro y
    refine ⟨φ.hom y, ?_⟩
    apply φ.hom.injective
    rw [hφ]
  · intro hsurj
    have hbij : Function.Bijective (algebraMap k K) := ⟨(algebraMap k K).injective, hsurj⟩
    let e : k ≃+* K := RingEquiv.ofBijective (algebraMap k K) hbij
    refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom), ?_⟩
    rw [← Spec.map_comp, Spec.map_eq_id]
    ext x
    change e.symm (algebraMap k K x) = x
    exact e.symm_apply_apply x

end MO407935Aux

theorem OMA.solution : type_of% @OMA.S_mo_407935_c2.main := by
  intro k _
  refine ⟨fun S F sS sF ⟨x, hx⟩ => ⟨?_, ?_⟩, fun K _ _ => MO407935Aux.fieldPart k K⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨x ≫ σ ≫ pullback.snd sS sF, ?_⟩
    calc (x ≫ σ ≫ pullback.snd sS sF) ≫ sF = x ≫ σ ≫ (pullback.snd sS sF ≫ sF) := by
          simp only [Category.assoc]
      _ = x ≫ σ ≫ (pullback.fst sS sF ≫ sS) := by rw [pullback.condition]
      _ = x ≫ (σ ≫ pullback.fst sS sF) ≫ sS := by simp only [Category.assoc]
      _ = 𝟙 _ := by rw [hσ, Category.id_comp, hx]
  · rintro ⟨y, hy⟩
    refine ⟨pullback.lift (𝟙 S) (sS ≫ y) (by rw [Category.id_comp, Category.assoc, hy,
      Category.comp_id]), pullback.lift_fst _ _ _⟩
