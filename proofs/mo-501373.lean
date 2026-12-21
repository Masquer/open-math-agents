import OMAStatements.S_mo_501373
import Mathlib

namespace OMA.MO501373

open OMA.S_mo_501373

open OMA.S_mo_501373

open CategoryTheory TensorProduct
theorem main' : 
    (∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
      [DiscreteTopology Y] [ContinuousSMul ℂ Y], Subsingleton Y) ∧
    (∀ {C : Type} [Category.{0} C] (r : ℕ) (D : Charts C r),
      ∃ e : D.extended ≅ D.topological,
        (∀ (i : C) (b : D.B i) (v : Fin r → D.A i),
          e.hom.app i (D.e i (b ⊗ₜ[D.A i] v)) =
            D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b)) ∧
        (∀ {T : Type 1} [Category.{1} T] (F : (C ⥤ AddCommGrpCat.{0}) ⥤ T),
          Nonempty (F.obj D.extended ≅ F.obj D.topological)))
    := by
  refine ⟨?_, ?_⟩
  · intro Y _ _ _ _ _
    have h : ∀ y : Y, y = 0 := by
      intro y
      have hc : Continuous (fun t : ℂ => t • y) := continuous_id.smul continuous_const
      have hl : IsLocallyConstant (fun t : ℂ => t • y) := (IsLocallyConstant.iff_continuous _).mpr hc
      have h01 : (1 : ℂ) • y = (0 : ℂ) • y := hl.apply_eq_of_preconnectedSpace 1 0
      rwa [one_smul, zero_smul] at h01
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  · intro C _ r D
    have hφ : ∀ i : C, ∃ ψ : (D.B i ⊗[D.A i] (Fin r → D.A i)) ≃+ (Fin r → D.B i), ∀ (b : D.B i) (v : Fin r → D.A i), ψ (b ⊗ₜ[D.A i] v) = fun l => algebraMap (D.A i) (D.B i) (v l) * b := by
      intro i
      refine ⟨(TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r)).toAddEquiv, ?_⟩
      intro b v
      show (TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r)) (b ⊗ₜ[D.A i] v) = _
      rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
      funext l
      exact Algebra.smul_def (v l) b
    have hη0 : ∀ i : C, ∃ η : D.extended.obj i ≅ D.topological.obj i, ∀ (b : D.B i) (v : Fin r → D.A i), η.hom (D.e i (b ⊗ₜ[D.A i] v)) = D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b) := by
      intro i
      obtain ⟨ψ, hψ⟩ := hφ i
      refine ⟨AddEquiv.toAddCommGrpIso ((D.e i).symm.trans (ψ.trans (D.t i))), ?_⟩
      intro b v
      show D.t i (ψ ((D.e i).symm (D.e i (b ⊗ₜ[D.A i] v)))) = _
      rw [AddEquiv.symm_apply_apply, hψ]
    choose η hη using hη0
    have key : ∀ {i j : C} (f : i ⟶ j) (z : D.B i ⊗[D.A i] (Fin r → D.A i)), (η j).hom (D.extended.map f (D.e i z)) = D.topological.map f ((η i).hom (D.e i z)) := by
      intro i j f z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b v =>
        have s1 : (η j).hom (D.extended.map f (D.e i (b ⊗ₜ[D.A i] v))) = D.t j (fun l => algebraMap (D.A j) (D.B j) (OMA.S_mo_501373.act (D.matrix f) (D.ra f ∘ v) l) * D.rb f b) := (congrArg (fun y => (η j).hom y) (D.changeE f b v)).trans (hη j _ _)
        have s2 : D.topological.map f ((η i).hom (D.e i (b ⊗ₜ[D.A i] v))) = D.t j (OMA.S_mo_501373.act (fun l m => algebraMap (D.A j) (D.B j) (D.matrix f l m)) (D.rb f ∘ fun l => algebraMap (D.A i) (D.B i) (v l) * b)) := (congrArg (fun y => D.topological.map f y) (hη i b v)).trans (D.changeT f _)
        refine s1.trans (Eq.trans ?_ s2.symm)
        congr 1
        funext l
        show algebraMap (D.A j) (D.B j) (∑ m, D.matrix f l m * D.ra f (v m)) * D.rb f b = ∑ m, algebraMap (D.A j) (D.B j) (D.matrix f l m) * D.rb f (algebraMap (D.A i) (D.B i) (v m) * b)
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [map_mul, map_mul, D.compat]
        ring
      | add z1 z2 h1 h2 => simp only [map_add, h1, h2]
    have hnat : ∀ {i j : C} (f : i ⟶ j), D.extended.map f ≫ (η j).hom = (η i).hom ≫ D.topological.map f := by
      intro i j f
      apply AddCommGrpCat.ext
      intro x
      obtain ⟨z, rfl⟩ := (D.e i).surjective x
      exact (AddCommGrpCat.comp_apply _ _ _).trans ((key f z).trans (AddCommGrpCat.comp_apply _ _ _).symm)
    obtain ⟨e, he⟩ : ∃ e : D.extended ≅ D.topological, ∀ i, e.hom.app i = (η i).hom := ⟨NatIso.ofComponents η (fun f => hnat f), fun i => rfl⟩
    refine ⟨e, ?_, ?_⟩
    · intro i b v
      rw [he]
      exact hη i b v
    · intro T _ F
      exact ⟨F.mapIso e⟩

end OMA.MO501373

theorem OMA.solution : type_of% @OMA.S_mo_501373.main := by
  exact OMA.MO501373.main'
