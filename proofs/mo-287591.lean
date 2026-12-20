import OMAStatements.S_mo_287591
import Mathlib

namespace OMA.MO287591

open OMA.S_mo_287591

open OMA.S_mo_287591

open CategoryTheory
theorem main' : 
    ∀ (k : Type) [Field k] (C D : Type 1)
    [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D]
    (I : C ⥤ D) (L R : D ⥤ C) (S T : D ⥤ D)
    (e : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] (I.obj X ⟶ I.obj Y))
    (a : ∀ (Y : C) (Z : D), (Y ⟶ R.obj Z) ≃ₗ[k] (I.obj Y ⟶ Z))
    (b : ∀ (Z : D) (X : C), (L.obj Z ⟶ X) ≃ₗ[k] (Z ⟶ I.obj X)),
    (∀ {X Y : C} (f : X ⟶ Y), e X Y f = I.map f) →
    (∀ {Y Y' : C} {Z Z' : D} (g : Y' ⟶ Y) (t : Y ⟶ R.obj Z) (v : Z ⟶ Z'),
      a Y' Z' (g ≫ t ≫ R.map v) = I.map g ≫ a Y Z t ≫ v) →
    (∀ {Z Z' : D} {X X' : C} (v : Z' ⟶ Z) (t : L.obj Z ⟶ X) (f : X ⟶ X'),
      b Z' X' (L.map v ≫ t ≫ f) = v ≫ b Z X t ≫ I.map f) →
    SerrePair (k := k) S T → SerrePair (k := k) (I ⋙ S ⋙ R) (I ⋙ T ⋙ L)
    := by
  intro k _ C D _ _ _ _ _ _ I L R S T e a b he ha hb hST
  obtain ⟨r, l, hr, hl⟩ := hST
  unfold OMA.S_mo_287591.SerrePair
  refine ⟨fun X Y => (a Y (S.obj (I.obj X))).trans ((r (I.obj X) (I.obj Y)).trans (e X Y).dualMap), fun X Y => (b (T.obj (I.obj Y)) X).trans ((l (I.obj X) (I.obj Y)).trans (e X Y).dualMap), ?_, ?_⟩
  · intro X Y X' Y' f g t h
    show r (I.obj X') (I.obj Y') (a Y' (S.obj (I.obj X')) (g ≫ t ≫ R.map (S.map (I.map f)))) (e X' Y' h) = r (I.obj X) (I.obj Y) (a Y (S.obj (I.obj X)) t) (e X Y (f ≫ h ≫ g))
    rw [ha g t (S.map (I.map f)), he h, he (f ≫ h ≫ g), hr (I.map f) (I.map g) (a Y (S.obj (I.obj X)) t) (I.map h), I.map_comp, I.map_comp]
  · intro X Y X' Y' f g t h
    show l (I.obj X') (I.obj Y') (b (T.obj (I.obj Y')) X' (L.map (T.map (I.map g)) ≫ t ≫ f)) (e X' Y' h) = l (I.obj X) (I.obj Y) (b (T.obj (I.obj Y)) X t) (e X Y (f ≫ h ≫ g))
    rw [hb (T.map (I.map g)) t f, he h, he (f ≫ h ≫ g), hl (I.map f) (I.map g) (b (T.obj (I.obj Y)) X t) (I.map h), I.map_comp, I.map_comp]

end OMA.MO287591

theorem OMA.solution : type_of% @OMA.S_mo_287591.main := by
  exact OMA.MO287591.main'
