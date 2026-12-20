import OMAStatements.S_mo_18932
import Mathlib

namespace OMA.MO18932

open OMA.S_mo_18932

open OMA.S_mo_18932

theorem main' : 
    ∀ (S : Type) [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S]
    [Module.Finite ℤ S] (I J : Ideal S),
    Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J
    := by
  intro S _ _ _ _ I J
  exact map_mul Ideal.absNorm I J

end OMA.MO18932

theorem OMA.solution : type_of% @OMA.S_mo_18932.main := by
  exact OMA.MO18932.main'
