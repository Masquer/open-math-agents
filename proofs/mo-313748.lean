import OMAStatements.S_mo_313748
import Mathlib

namespace OMA.MO313748

open OMA.S_mo_313748

open OMA.S_mo_313748

open CategoryTheory
theorem main' : 
    ∀ {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D),
      F.core.IsEquivalence → F.mapArrow.core.IsEquivalence → F.IsEquivalence
    := by
  intro C D _ _ F h1 h2
  have A : ∀ {E E' : Type} [Category.{0} E] [Category.{0} E'] (G : E ⥤ E'), G.core.IsEquivalence →
      ∀ {X Y : E} (e₁ e₂ : X ≅ Y), G.map e₁.hom = G.map e₂.hom → e₁.hom = e₂.hom := by
    intro E E' _ _ G hG X Y e₁ e₂ he
    have h3 : G.core.map (CoreHom.mk e₁ : (Core.mk X : Core E) ⟶ Core.mk Y) =
        G.core.map (CoreHom.mk e₂ : (Core.mk X : Core E) ⟶ Core.mk Y) := Core.hom_ext he
    have h4 := G.core.map_injective h3
    exact congrArg (fun k => (CoreHom.iso k).hom) h4
  have B : ∀ {E E' : Type} [Category.{0} E] [Category.{0} E'] (G : E ⥤ E'), G.core.IsEquivalence →
      ∀ (X Y : E) (α : G.obj X ≅ G.obj Y), ∃ α' : X ≅ Y, G.map α'.hom = α.hom := by
    intro E E' _ _ G hG X Y α
    obtain ⟨k, hk⟩ := G.core.map_surjective
      (CoreHom.mk α : G.core.obj (Core.mk X) ⟶ G.core.obj (Core.mk Y))
    exact ⟨CoreHom.iso k, congrArg (fun m => (CoreHom.iso m).hom) hk⟩
  have hE : F.EssSurj :=
    ⟨fun d => show ∃ X : C, Nonempty (F.obj X ≅ d) from
      ⟨(F.core.objPreimage (Core.mk d)).of, ⟨CoreHom.iso (F.core.objObjPreimageIso (Core.mk d)).hom⟩⟩⟩
  have hFa : F.Faithful := by
    constructor
    intro X Y f g hfg
    have key : ∃ (l : X ≅ X) (r : Y ≅ Y), F.map l.hom = 𝟙 (F.obj X) ∧ F.map r.hom = 𝟙 (F.obj Y) ∧
        l.hom ≫ g = f ≫ r.hom := by
      obtain ⟨ψ, hψ⟩ := B F.mapArrow h2 (Arrow.mk f) (Arrow.mk g)
        (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
          change 𝟙 _ ≫ F.map g = F.map f ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id, hfg]))
      exact ⟨Arrow.leftFunc.mapIso ψ, Arrow.rightFunc.mapIso ψ, congrArg CommaMorphism.left hψ,
        congrArg CommaMorphism.right hψ, Arrow.w ψ.hom⟩
    obtain ⟨l, r, h3, h4, hw⟩ := key
    have hl : l.hom = 𝟙 X := A F h1 l (Iso.refl X) (h3.trans (F.map_id X).symm)
    have hr : r.hom = 𝟙 Y := A F h1 r (Iso.refl Y) (h4.trans (F.map_id Y).symm)
    rw [hl, hr, Category.id_comp, Category.comp_id] at hw
    exact hw.symm
  have hFu : F.Full := by
    constructor
    intro X Y h
    have key : ∃ (P Q : C) (g : P ⟶ Q) (l : P ≅ X) (r : Q ≅ Y),
        F.map l.hom ≫ h = F.map g ≫ F.map r.hom := by
      obtain ⟨a, ⟨φ⟩⟩ : ∃ a : Arrow C, Nonempty (F.mapArrow.obj a ≅ Arrow.mk h) :=
        ⟨(F.mapArrow.core.objPreimage (Core.mk (Arrow.mk h))).of,
          ⟨CoreHom.iso (F.mapArrow.core.objObjPreimageIso (Core.mk (Arrow.mk h))).hom⟩⟩
      obtain ⟨l, hl⟩ := B F h1 a.left X (Arrow.leftFunc.mapIso φ)
      obtain ⟨r, hr⟩ := B F h1 a.right Y (Arrow.rightFunc.mapIso φ)
      refine ⟨a.left, a.right, a.hom, l, r, ?_⟩
      rw [hl, hr]
      exact Arrow.w φ.hom
    obtain ⟨P, Q, g, l, r, hk⟩ := key
    refine ⟨l.inv ≫ g ≫ r.hom, ?_⟩
    rw [F.map_comp, F.map_comp, ← hk, ← F.map_comp_assoc, l.inv_hom_id, F.map_id, Category.id_comp]
  exact { faithful := hFa, full := hFu, essSurj := hE }

end OMA.MO313748

theorem OMA.solution : type_of% @OMA.S_mo_313748.main := by
  exact OMA.MO313748.main'
