import OMAStatements.S_mo_453509
import Mathlib

namespace OMA.MO453509

open OMA.S_mo_453509

open OMA.S_mo_453509

theorem main' : 
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
      [AddCommGroup W] [Module k W] [Module.Finite k W] (f : V →ₗ[k] W),
      (Module.finrank k (LinearMap.ker f) : ℤ) -
        (Module.finrank k (W ⧸ LinearMap.range f) : ℤ) =
      (Module.finrank k V : ℤ) - (Module.finrank k W : ℤ)
    := by
  intro k V W _ _ _ _ _ _ _ f
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  omega

end OMA.MO453509

theorem OMA.solution : type_of% @OMA.S_mo_453509.main := by
  exact OMA.MO453509.main'
