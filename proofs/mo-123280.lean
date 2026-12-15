import OMAStatements.S_mo_123280
import Mathlib

namespace OMA.MO123280

open OMA.S_mo_123280

open OMA.S_mo_123280

open CategoryTheory
theorem main' : 
    ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (L : C ⥤ D) (R₀ : D → C)
      (ε : ∀ Y : D, L.obj (R₀ Y) ⟶ Y),
      (∀ (X : C) (Y : D) (f : L.obj X ⟶ Y), ∃! f' : X ⟶ R₀ Y, L.map f' ≫ ε Y = f) →
      (∃! Rmap : ∀ Y Y' : D, (Y ⟶ Y') → (R₀ Y ⟶ R₀ Y'),
          ∀ (Y Y' : D) (g : Y ⟶ Y'), L.map (Rmap Y Y' g) ≫ ε Y' = ε Y ≫ g) ∧
      ∃ (R : D ⥤ C) (adj : L ⊣ R), (∀ Y, R.obj Y = R₀ Y) ∧
        ∀ Y, HEq (adj.counit.app Y) (ε Y)
    := by
  intro C D _ _ L R₀ ε hU
  refine ⟨⟨fun Y Y' g => (hU (R₀ Y) Y' (ε Y ≫ g)).exists.choose,
    fun Y Y' g => (hU (R₀ Y) Y' (ε Y ≫ g)).exists.choose_spec, fun R' hR' => ?_⟩, ?_⟩
  · funext Y Y' g
    exact (hU (R₀ Y) Y' (ε Y ≫ g)).unique (hR' Y Y' g) (hU (R₀ Y) Y' (ε Y ≫ g)).exists.choose_spec
  · let e : ∀ X Y, (L.obj X ⟶ Y) ≃ (X ⟶ R₀ Y) := fun X Y =>
      { toFun := fun f => (hU X Y f).exists.choose
        invFun := fun f' => L.map f' ≫ ε Y
        left_inv := fun f => (hU X Y f).exists.choose_spec
        right_inv := fun f' =>
          (hU X Y (L.map f' ≫ ε Y)).unique (hU X Y (L.map f' ≫ ε Y)).exists.choose_spec rfl }
    have he : ∀ X' X Y (f : X' ⟶ X) (g : L.obj X ⟶ Y), e X' Y (L.map f ≫ g) = f ≫ e X Y g := by
      intro X' X Y f g
      refine (hU X' Y (L.map f ≫ g)).unique (hU X' Y (L.map f ≫ g)).exists.choose_spec ?_
      have h := (hU X Y g).exists.choose_spec
      show L.map (f ≫ (hU X Y g).exists.choose) ≫ ε Y = L.map f ≫ g
      rw [L.map_comp, Category.assoc, h]
    refine ⟨Adjunction.rightAdjointOfEquiv e he, Adjunction.adjunctionOfEquivRight e he,
      fun Y => rfl, fun Y => heq_of_eq ?_⟩
    have h : (Adjunction.adjunctionOfEquivRight e he).counit.app Y = L.map (𝟙 (R₀ Y)) ≫ ε Y := rfl
    rw [h, L.map_id, Category.id_comp]

end OMA.MO123280

theorem OMA.solution : type_of% @OMA.S_mo_123280.main := by
  exact OMA.MO123280.main'
