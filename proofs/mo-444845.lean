import OMAStatements.S_mo_444845
import Mathlib

namespace OMA.MO444845

open OMA.S_mo_444845

open OMA.S_mo_444845

open CategoryTheory
theorem main' : 
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        (T : C) (T₁ T₂ : D) (u₁ : T ⟶ ι.obj T₁) (u₂ : T ⟶ ι.obj T₂),
        IsUnivQuotient ι T T₁ u₁ → IsUnivQuotient ι T T₂ u₂ →
        ∃ (e : T₁ ≅ T₂), u₁ ≫ ι.map e.hom = u₂ ∧ u₂ ≫ ι.map e.inv = u₁) ∧
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        [ι.Full] [ι.Faithful] (X : D),
        IsUnivQuotient ι (ι.obj X) X (𝟙 (ι.obj X))) ∧
    (∀ {C D : Type*} [Category C] [Category D] (L : C ⥤ D) (ι : D ⥤ C)
        (adj : L ⊣ ι) (T : C),
        IsUnivQuotient ι T (L.obj T) (adj.unit.app T)) ∧
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        (T₁ T₂ P_C : C) (j₁ : T₁ ⟶ P_C) (j₂ : T₂ ⟶ P_C)
        (_hPC : ∀ {Z : C} (g₁ : T₁ ⟶ Z) (g₂ : T₂ ⟶ Z),
          ∃! g : P_C ⟶ Z, j₁ ≫ g = g₁ ∧ j₂ ≫ g = g₂)
        (T₁' T₂' P_D : D) (k₁ : T₁' ⟶ P_D) (k₂ : T₂' ⟶ P_D)
        (_hPD : ∀ {A : D} (f₁ : T₁' ⟶ A) (f₂ : T₂' ⟶ A),
          ∃! f : P_D ⟶ A, k₁ ≫ f = f₁ ∧ k₂ ≫ f = f₂)
        (u₁ : T₁ ⟶ ι.obj T₁') (u₂ : T₂ ⟶ ι.obj T₂'),
        IsUnivQuotient ι T₁ T₁' u₁ → IsUnivQuotient ι T₂ T₂' u₂ →
        ∃ u : P_C ⟶ ι.obj P_D,
          j₁ ≫ u = u₁ ≫ ι.map k₁ ∧
          j₂ ≫ u = u₂ ≫ ι.map k₂ ∧
          IsUnivQuotient ι P_C P_D u) ∧
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        (T : C) (T' : D) (u : T ⟶ ι.obj T'),
        IsUnivQuotient ι T T' u ↔
        ∀ A : Dᵒᵖ, Function.Bijective (fun f : A ⟶ Opposite.op T' => ι.op.map f ≫ u.op)) ∧
    (∀ {C D : Type*} [Category C] [Category D] (ι : D ⥤ C)
        (T : C) (A : D)
        (zC : T ⟶ ι.obj A) (twoC : (T ⟶ ι.obj A) → (T ⟶ ι.obj A))
        (zD : ∀ T' : D, T' ⟶ A) (twoD : ∀ T' : D, (T' ⟶ A) → (T' ⟶ A))
        (_hz : ∀ (T' : D) (u : T ⟶ ι.obj T'), u ≫ ι.map (zD T') = zC)
        (_htwo : ∀ (T' : D) (u : T ⟶ ι.obj T') (f : T' ⟶ A),
          u ≫ ι.map (twoD T' f) = twoC (u ≫ ι.map f))
        (_htf : ∀ (T' : D) (f : T' ⟶ A), twoD T' f = zD T' → f = zD T')
        (α : T ⟶ ι.obj A),
        α ≠ zC → twoC α = zC →
        ¬ ∃ (T' : D) (u : T ⟶ ι.obj T'), IsUnivQuotient ι T T' u)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _ ι T T₁ T₂ u₁ u₂ h1 h2
    obtain ⟨f, hf⟩ : ∃ f : T₁ ⟶ T₂, u₁ ≫ ι.map f = u₂ := (h1 T₂).2 u₂
    obtain ⟨g, hg⟩ : ∃ g : T₂ ⟶ T₁, u₂ ≫ ι.map g = u₁ := (h2 T₁).2 u₁
    have e1 : f ≫ g = 𝟙 T₁ := (h1 T₁).1 (show u₁ ≫ ι.map (f ≫ g) = u₁ ≫ ι.map (𝟙 T₁) by
      rw [ι.map_comp, ← Category.assoc, hf, hg, ι.map_id, Category.comp_id])
    have e2 : g ≫ f = 𝟙 T₂ := (h2 T₂).1 (show u₂ ≫ ι.map (g ≫ f) = u₂ ≫ ι.map (𝟙 T₂) by
      rw [ι.map_comp, ← Category.assoc, hg, hf, ι.map_id, Category.comp_id])
    exact ⟨⟨f, g, e1, e2⟩, hf, hg⟩
  · intro C D _ _ ι _ _ X A
    refine ⟨fun f g h => ι.map_injective ?_, fun y => ⟨ι.preimage y, ?_⟩⟩
    · exact (Category.id_comp (ι.map f)).symm.trans (h.trans (Category.id_comp (ι.map g)))
    · exact (Category.id_comp (ι.map (ι.preimage y))).trans (ι.map_preimage y)
  · intro C D _ _ L ι adj T A
    have h : (fun f : L.obj T ⟶ A => adj.unit.app T ≫ ι.map f) = ⇑(adj.homEquiv T A) :=
      funext fun f => by rw [Adjunction.homEquiv_unit]
    rw [h]
    exact (adj.homEquiv T A).bijective
  · intro C D _ _ ι T₁ T₂ P_C j₁ j₂ hPC T₁' T₂' P_D k₁ k₂ hPD u₁ u₂ h1 h2
    obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := hPC (u₁ ≫ ι.map k₁) (u₂ ≫ ι.map k₂)
    have key1 : ∀ (A : D) (f : P_D ⟶ A), u₁ ≫ ι.map (k₁ ≫ f) = j₁ ≫ u ≫ ι.map f := fun A f => by
      rw [ι.map_comp, ← Category.assoc, ← hu1, Category.assoc]
    have key2 : ∀ (A : D) (f : P_D ⟶ A), u₂ ≫ ι.map (k₂ ≫ f) = j₂ ≫ u ≫ ι.map f := fun A f => by
      rw [ι.map_comp, ← Category.assoc, ← hu2, Category.assoc]
    refine ⟨u, hu1, hu2, fun A => ⟨fun f f' hff => ?_, fun y => ?_⟩⟩
    · have hff' : u ≫ ι.map f = u ≫ ι.map f' := hff
      have a1 : k₁ ≫ f = k₁ ≫ f' := (h1 A).1 (show u₁ ≫ ι.map (k₁ ≫ f) = u₁ ≫ ι.map (k₁ ≫ f') by
        rw [key1, key1, hff'])
      have a2 : k₂ ≫ f = k₂ ≫ f' := (h2 A).1 (show u₂ ≫ ι.map (k₂ ≫ f) = u₂ ≫ ι.map (k₂ ≫ f') by
        rw [key2, key2, hff'])
      obtain ⟨w, -, hw⟩ := hPD (k₁ ≫ f') (k₂ ≫ f')
      exact (hw f ⟨a1, a2⟩).trans (hw f' ⟨rfl, rfl⟩).symm
    · obtain ⟨f₁, hf₁⟩ : ∃ f₁ : T₁' ⟶ A, u₁ ≫ ι.map f₁ = j₁ ≫ y := (h1 A).2 (j₁ ≫ y)
      obtain ⟨f₂, hf₂⟩ : ∃ f₂ : T₂' ⟶ A, u₂ ≫ ι.map f₂ = j₂ ≫ y := (h2 A).2 (j₂ ≫ y)
      obtain ⟨f, ⟨hf1, hf2⟩, -⟩ := hPD f₁ f₂
      obtain ⟨w, -, hw⟩ := hPC (j₁ ≫ y) (j₂ ≫ y)
      refine ⟨f, ?_⟩
      change u ≫ ι.map f = y
      refine (hw (u ≫ ι.map f) ⟨?_, ?_⟩).trans (hw y ⟨rfl, rfl⟩).symm
      · rw [← key1, hf1, hf₁]
      · rw [← key2, hf2, hf₂]
  · intro C D _ _ ι T T' u
    have key : ∀ (A : Dᵒᵖ) (f : A ⟶ Opposite.op T'),
        ι.op.map f ≫ u.op = (u ≫ ι.map f.unop).op := fun A f => rfl
    constructor
    · intro h A
      refine ⟨fun f g hfg => ?_, fun y => ?_⟩
      · have h' : ι.op.map f ≫ u.op = ι.op.map g ≫ u.op := hfg
        rw [key, key] at h'
        exact Quiver.Hom.unop_inj ((h A.unop).1 (Quiver.Hom.op_inj h'))
      · obtain ⟨f, hf⟩ : ∃ f : T' ⟶ A.unop, u ≫ ι.map f = y.unop := (h A.unop).2 y.unop
        refine ⟨f.op, ?_⟩
        change ι.op.map f.op ≫ u.op = y
        rw [key, Quiver.Hom.unop_op, hf, Quiver.Hom.op_unop]
    · intro h A
      refine ⟨fun f g hfg => ?_, fun y => ?_⟩
      · have h' : u ≫ ι.map f = u ≫ ι.map g := hfg
        have h2 : ι.op.map f.op ≫ u.op = ι.op.map g.op ≫ u.op := by
          rw [key, key, Quiver.Hom.unop_op, Quiver.Hom.unop_op, h']
        exact Quiver.Hom.op_inj ((h (Opposite.op A)).1 h2)
      · obtain ⟨f, hf⟩ : ∃ f : Opposite.op A ⟶ Opposite.op T', ι.op.map f ≫ u.op = y.op :=
          (h (Opposite.op A)).2 y.op
        refine ⟨f.unop, ?_⟩
        change u ≫ ι.map f.unop = y
        rw [key] at hf
        exact Quiver.Hom.op_inj hf
  · rintro C D _ _ ι T A zC twoC zD twoD hz htwo htf α hα h2 ⟨T', u, hu⟩
    obtain ⟨f, hf⟩ : ∃ f : T' ⟶ A, u ≫ ι.map f = α := (hu A).2 α
    have h3 : twoD T' f = zD T' := (hu A).1 (show u ≫ ι.map (twoD T' f) = u ≫ ι.map (zD T') by
      rw [htwo, hf, h2, hz])
    refine hα ?_
    rw [← hf, htf T' f h3, hz]

end OMA.MO444845

theorem OMA.solution : type_of% @OMA.S_mo_444845.main := by
  exact OMA.MO444845.main'
