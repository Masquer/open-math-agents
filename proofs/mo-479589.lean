import OMAStatements.S_mo_479589
import Mathlib

namespace OMA.MO479589

open OMA.S_mo_479589

open OMA.S_mo_479589

theorem main' : 
    (∀ (G X : Type) [Group G] [MulAction G X],
      Function.Injective (fun p : G × X => (p.1 • p.2, p.2)) ↔
      ∀ (g : G) (x : X), g • x = x → g = 1) ∧
    (∀ (G : Type) [Group G],
      Function.Injective (fun p : G × PUnit => (p.2, p.2)) ↔ Subsingleton G)
    := by
  constructor
  · intro G X _ _
    constructor
    · intro hinj g x hgx
      have h1 : ((g, x) : G × X) = (1, x) := by
        apply hinj
        show (g • x, x) = ((1 : G) • x, x)
        rw [hgx, one_smul]
      exact congrArg Prod.fst h1
    · intro hfree
      rintro ⟨g, x⟩ ⟨h, y⟩ heq
      have h2 : x = y := congrArg Prod.snd heq
      subst h2
      have h1 : g • x = h • x := congrArg Prod.fst heq
      have h3 : (h⁻¹ * g) • x = x := by
        rw [mul_smul, h1, inv_smul_smul]
      have h4 := hfree _ x h3
      have h5 : g = h := (inv_mul_eq_one.mp h4).symm
      rw [h5]
  · intro G _
    constructor
    · intro hinj
      refine ⟨fun a b => ?_⟩
      have h1 : ((a, PUnit.unit) : G × PUnit) = (b, PUnit.unit) := hinj rfl
      exact congrArg Prod.fst h1
    · intro hsub p q _
      exact Subsingleton.elim p q

end OMA.MO479589

theorem OMA.solution : type_of% @OMA.S_mo_479589.main := by
  exact OMA.MO479589.main'
