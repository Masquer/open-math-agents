import OMAStatements.S_mo_100876
import Mathlib

namespace OMA.MO100876

open OMA.S_mo_100876

open OMA.S_mo_100876

theorem main' : 
    ∀ f : ℕ → ℕ, ∃ g : ℕ → ℕ, Monotone g ∧ ∀ n, f n ≤ g n
    := by
  intro f
  refine ⟨fun n => (Finset.range (n + 1)).sup f, fun a b h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h)), fun n => ?_⟩
  exact Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self n))

end OMA.MO100876

theorem OMA.solution : type_of% @OMA.S_mo_100876.main := by
  exact OMA.MO100876.main'
