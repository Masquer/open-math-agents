import OMAStatements.S_mo_26346
import Mathlib

namespace OMA.MO26346

open OMA.S_mo_26346

open OMA.S_mo_26346

theorem main' : 
    ∀ v f k : ℕ, v + f = k + 2 → 0 < f → (v : ℝ) / (k + 2) < 1
    := by
  intro v f k h hf
  have hv : v < k + 2 := by omega
  have hr : (v : ℝ) < (k : ℝ) + 2 := by exact_mod_cast hv
  rw [div_lt_one (by positivity)]
  exact hr

end OMA.MO26346

theorem OMA.solution : type_of% @OMA.S_mo_26346.main := by
  exact OMA.MO26346.main'
