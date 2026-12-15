import OMAStatements.S_mo_329889
import Mathlib

namespace OMA.MO329889

open OMA.S_mo_329889

open OMA.S_mo_329889

open CategoryTheory

theorem main' : 
    ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G),
      G.ReflectsIsomorphisms → (G.IsEquivalence ↔ ∀ M : C, IsIso (adj.unit.app M))
    := by
  intro C D _ _ F G adj hG
  constructor
  · intro hE M
    have hF : F.IsEquivalence := adj.isEquivalence_left_of_isEquivalence_right
    have h1 : IsIso adj.unit := inferInstance
    exact inferInstance
  · intro hU
    have hC : ∀ Y : D, IsIso (adj.counit.app Y) := by
      intro Y
      have h3 : adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y) = 𝟙 _ :=
        adj.right_triangle_components Y
      have h4 : IsIso (adj.unit.app (G.obj Y)) := hU (G.obj Y)
      have h5 : IsIso (adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y)) := by
        rw [h3]
        infer_instance
      have h2 : IsIso (G.map (adj.counit.app Y)) :=
        IsIso.of_isIso_comp_left (adj.unit.app (G.obj Y)) _
      exact isIso_of_reflects_iso _ G
    exact adj.toEquivalence.isEquivalence_inverse

end OMA.MO329889

theorem OMA.solution : type_of% @OMA.S_mo_329889.main := by
  exact OMA.MO329889.main'
