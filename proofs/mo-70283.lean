import OMAStatements.S_mo_70283
import Mathlib

namespace OMA.MO70283

open OMA.S_mo_70283

open OMA.S_mo_70283

theorem main' : 
    ∀ (K : Type) [Field K] (D : Derivation ℤ K K) (t f : K), t ≠ 0 → f ≠ 0 → D t ≠ 0 →
      Dt D t (Dt D t f) + p1 D t f * Dt D t f + p2 D t f * f = 0
    := by
  intro K _ D t f ht hf hDt
  simp only [OMA.S_mo_70283.Dt, OMA.S_mo_70283.p1, OMA.S_mo_70283.p2, OMA.S_mo_70283.G1,
    OMA.S_mo_70283.G2, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

end OMA.MO70283

theorem OMA.solution : type_of% @OMA.S_mo_70283.main := by
  exact OMA.MO70283.main'
