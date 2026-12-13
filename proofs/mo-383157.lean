import OMAStatements.S_mo_383157
import Mathlib

namespace OMA.MO383157

open OMA.S_mo_383157

open OMA.S_mo_383157

theorem vc_pos (n m : ℤ) (h : n + m = 0) :
    virasoroCocycle n m = ((n : ℚ) ^ 3 - (n : ℚ)) / 12 := by
  unfold virasoroCocycle
  rw [if_pos h]

theorem vc_neg (n m : ℤ) (h : ¬ (n + m = 0)) : virasoroCocycle n m = 0 := by
  unfold virasoroCocycle
  rw [if_neg h]

theorem p1 (n m : ℤ) : virasoroCocycle n m = -virasoroCocycle m n := by
  by_cases h : n + m = 0
  · have h' : m + n = 0 := by omega
    rw [vc_pos n m h, vc_pos m n h']
    have e : m = -n := by omega
    subst e
    push_cast
    ring
  · have h' : ¬ (m + n = 0) := by omega
    rw [vc_neg n m h, vc_neg m n h', neg_zero]

theorem p2 (n m k : ℤ) :
    ((n - m : ℤ) : ℚ) * virasoroCocycle (n + m) k +
    ((m - k : ℤ) : ℚ) * virasoroCocycle (m + k) n +
    ((k - n : ℤ) : ℚ) * virasoroCocycle (k + n) m = 0 := by
  by_cases h : n + m + k = 0
  · have h2 : m + k + n = 0 := by omega
    have h3 : k + n + m = 0 := by omega
    rw [vc_pos (n + m) k h, vc_pos (m + k) n h2, vc_pos (k + n) m h3]
    have e : k = -n - m := by omega
    subst e
    push_cast
    ring
  · have h2 : ¬ (m + k + n = 0) := by omega
    have h3 : ¬ (k + n + m = 0) := by omega
    rw [vc_neg (n + m) k h, vc_neg (m + k) n h2, vc_neg (k + n) m h3]
    ring

theorem main' : 
    (∀ n m : ℤ, virasoroCocycle n m = -virasoroCocycle m n) ∧
    (∀ n m k : ℤ,
      ((n - m : ℤ) : ℚ) * virasoroCocycle (n + m) k +
      ((m - k : ℤ) : ℚ) * virasoroCocycle (m + k) n +
      ((k - n : ℤ) : ℚ) * virasoroCocycle (k + n) m = 0)
    := by
  exact ⟨p1, p2⟩

end OMA.MO383157

theorem OMA.solution : type_of% @OMA.S_mo_383157.main := by
  exact OMA.MO383157.main'
