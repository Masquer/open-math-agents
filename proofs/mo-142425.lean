import OMAStatements.S_mo_142425
import Mathlib

namespace OMA.MO142425

open OMA.S_mo_142425

open OMA.S_mo_142425

theorem main' : 
    (∀ (P : CohomologyProfile) (m : Int),
      ModuleRegular P m → SheafRegular P m) ∧
    (∀ (P : CohomologyProfile) (m : Int),
      ModuleRegular P m ↔
        SheafRegular P m ∧
        (∀ d : Int, d > m → P.dimH 0 d = 0) ∧
        (∀ d : Int, d ≥ m → P.dimH 1 d = 0)) ∧
    (∀ (P : CohomologyProfile),
      (∀ d : Int, P.dimH 0 d = 0) →
      (∀ d : Int, P.dimH 1 d = 0) →
      ∀ (m : Int), ModuleRegular P m ↔ SheafRegular P m) ∧
    (∀ (P : CohomologyProfile) (r : Int),
      (∀ m : Int, SheafRegular (truncateProfile P r) m ↔ SheafRegular P m) ∧
      (P.dimSheafH 0 (r - 1) ≠ 0 →
        ∀ m : Int, m < r → ¬ ModuleRegular (truncateProfile P r) m)) ∧
    (∀ r : Int, 2 ≤ r →
      ∃ P : CohomologyProfile,
        SheafRegular P 1 ∧
        ¬ SheafRegular P 0 ∧
        ModuleRegular P r ∧
        (∀ m : Int, m < r → ¬ ModuleRegular P m))
    := by
  have p1 : ∀ (P : OMA.S_mo_142425.CohomologyProfile) (m : ℤ),
      OMA.S_mo_142425.ModuleRegular P m → OMA.S_mo_142425.SheafRegular P m := by
    intro P m h j hj d hd
    rw [P.serre_comparison j hj d]
    exact h (j + 1) d (by omega)
  have p2 : ∀ (P : OMA.S_mo_142425.CohomologyProfile) (m : ℤ),
      OMA.S_mo_142425.ModuleRegular P m ↔
        OMA.S_mo_142425.SheafRegular P m ∧
        (∀ d : ℤ, d > m → P.dimH 0 d = 0) ∧
        (∀ d : ℤ, d ≥ m → P.dimH 1 d = 0) := by
    intro P m
    constructor
    · intro h
      exact ⟨p1 P m h, fun d hd => h 0 d (by omega), fun d hd => h 1 d (by omega)⟩
    · rintro ⟨hs, h0, h1⟩ i d hd
      match i, hd with
      | 0, hd => exact h0 d (by omega)
      | 1, hd => exact h1 d (by omega)
      | k + 2, hd =>
        exact (P.serre_comparison (k + 1) (by omega) d).symm.trans
          (hs (k + 1) (by omega) d (by omega))
  refine ⟨p1, p2, ?_, ?_, ?_⟩
  · intro P h0 h1 m
    rw [p2 P m]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, fun d _ => h0 d, fun d _ => h1 d⟩
  · intro P r
    refine ⟨fun m => Iff.rfl, fun hne m hm hreg => ?_⟩
    have h := hreg 1 (r - 1) (by omega)
    have h' : (if r - 1 < r then P.dimSheafH 0 (r - 1) else 0) = 0 := h
    have hlt : r - 1 < r := by omega
    rw [if_pos hlt] at h'
    exact hne h'
  · intro r hr
    refine ⟨
      { dimH := fun i d => if i = 0 ∧ d = r then 1 else if i = 2 ∧ d = -1 then 1 else 0
        dimSheafH := fun j d => if j = 1 ∧ d = -1 then 1 else 0
        dimMod := fun d => if d = r then 1 else 0
        serre_comparison := fun j _ d => by
          show (if j = 1 ∧ d = -1 then (1 : ℕ) else 0)
            = (if j + 1 = 0 ∧ d = r then 1 else if j + 1 = 2 ∧ d = -1 then 1 else 0)
          by_cases hc : j = 1 ∧ d = -1
          · rw [if_pos hc, if_neg (by omega), if_pos (by omega)]
          · rw [if_neg hc, if_neg (by omega), if_neg (by omega)]
        exact_euler := fun d => by
          show (if (0 : ℕ) = 0 ∧ d = r then (1 : ℕ) else if (0 : ℕ) = 2 ∧ d = -1 then 1 else 0)
              + (if (0 : ℕ) = 1 ∧ d = -1 then 1 else 0)
            = (if d = r then 1 else 0)
              + (if (1 : ℕ) = 0 ∧ d = r then 1 else if (1 : ℕ) = 2 ∧ d = -1 then 1 else 0)
          by_cases hd : d = r <;> simp [hd] },
      ?_, ?_, ?_, ?_⟩
    · intro j _ d hd
      show (if j = 1 ∧ d = -1 then (1 : ℕ) else 0) = 0
      exact if_neg (by omega)
    · intro h
      have h1 := h 1 (le_refl 1) (-1) (by omega)
      have h2 : (if (1 : ℕ) = 1 ∧ (-1 : ℤ) = -1 then (1 : ℕ) else 0) = 0 := h1
      simp at h2
    · intro i d hd
      show (if i = 0 ∧ d = r then (1 : ℕ) else if i = 2 ∧ d = -1 then 1 else 0) = 0
      rw [if_neg (by omega), if_neg (by omega)]
    · intro m hm h
      have h1 := h 0 r (by omega)
      have h2 : (if (0 : ℕ) = 0 ∧ r = r then (1 : ℕ)
          else if (0 : ℕ) = 2 ∧ r = -1 then 1 else 0) = 0 := h1
      simp at h2

end OMA.MO142425

theorem OMA.solution : type_of% @OMA.S_mo_142425.main := by
  exact OMA.MO142425.main'
