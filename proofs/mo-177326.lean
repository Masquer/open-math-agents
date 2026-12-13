import OMAStatements.S_mo_177326
import Mathlib

namespace OMA.MO177326

open OMA.S_mo_177326

open OMA.S_mo_177326

theorem main' : 
    ∀ (L : Type) [LinearOrder L] (D : Set L),
      (∀ x y : L, x < y → ∃ d ∈ D, x < d ∧ d < y) →
      Cardinal.mk L ≤ (2 : Cardinal.{0}) ^ Cardinal.mk D
    := by
  intro L _ D hD
  have hinj : Function.Injective (fun x : L => {d : D | (d : L) < x}) := by
    intro x y hxy
    have hxy' : {d : D | (d : L) < x} = {d : D | (d : L) < y} := hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨d, hd, h1, h2⟩ := hD x y h
      have hm : (⟨d, hd⟩ : D) ∈ {d : D | (d : L) < x} := by
        rw [hxy']
        exact h2
      exact lt_asymm h1 hm
    · obtain ⟨d, hd, h1, h2⟩ := hD y x h
      have hm : (⟨d, hd⟩ : D) ∈ {d : D | (d : L) < y} := by
        rw [← hxy']
        exact h2
      exact lt_asymm h1 hm
  have hle := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set] at hle
  exact hle

end OMA.MO177326

theorem OMA.solution : type_of% @OMA.S_mo_177326.main := by
  exact OMA.MO177326.main'
