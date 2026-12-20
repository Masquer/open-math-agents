import OMAStatements.S_mo_152180
import Mathlib

namespace OMA.MO152180

open OMA.S_mo_152180

open OMA.S_mo_152180

theorem main' : 
    ∀ (s t : ℂ), 0 < s.re → 0 < t.re →
    Complex.Gamma s * Complex.Gamma t
      = Complex.Gamma (s + t) * Complex.betaIntegral s t
    := by
  intro s t hs ht
  exact Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht

end OMA.MO152180

theorem OMA.solution : type_of% @OMA.S_mo_152180.main := by
  exact OMA.MO152180.main'
