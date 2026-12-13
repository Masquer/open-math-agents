import OMAStatements.S_mo_486070
import Mathlib

namespace OMA.MO486070

open OMA.S_mo_486070

open OMA.S_mo_486070

theorem main' : 
    ∀ H : AddSubgroup ℚ, H.index ≠ 0 → H = ⊤
    := by
  intro H hH
  have hq : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hH
  rw [eq_top_iff]
  intro x _
  have h := AddSubgroup.nsmul_index_mem H (x / (H.index : ℚ))
  have e : H.index • (x / (H.index : ℚ)) = x := by
    rw [nsmul_eq_mul]
    field_simp
  rw [e] at h
  exact h

end OMA.MO486070

theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  exact OMA.MO486070.main'
