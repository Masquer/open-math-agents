import OMAStatements.S_mo_347925
import Mathlib

namespace OMA.MO347925

open OMA.S_mo_347925

open OMA.S_mo_347925

theorem main' : 
    ∀ (G : Type) [Group G] (n : ℕ)
    (φ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ),
    φ 1 = 1 ∧ ∀ g h : G, φ (g * h) = φ g * φ h
    := by
  intro G _ n φ
  exact ⟨map_one φ, map_mul φ⟩

end OMA.MO347925

theorem OMA.solution : type_of% @OMA.S_mo_347925.main := by
  exact OMA.MO347925.main'
