import OMAStatements.S_mo_393574
import Mathlib

namespace OMA.MO393574

open OMA.S_mo_393574

open OMA.S_mo_393574

theorem pp_succ (n : ℕ) (q : ℤ) : projPoly (n + 1) q = projPoly n q + q ^ (n + 1) := by
  unfold projPoly
  exact Finset.sum_range_succ (fun k => q ^ k) (n + 1)

theorem pp_geom (n : ℕ) (q : ℤ) : (q - 1) * projPoly n q = q ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [projPoly]
  | succ n ih =>
    rw [pp_succ, mul_add, ih]
    ring

theorem pp_one (n : ℕ) : projPoly n 1 = (n : ℤ) + 1 := by
  induction n with
  | zero => simp [projPoly]
  | succ n ih =>
    rw [pp_succ, ih, one_pow]
    omega

theorem pp_neg (n : ℕ) : projPoly n (-1) = if Even n then 1 else 0 := by
  induction n with
  | zero => simp [projPoly]
  | succ n ih =>
    rw [pp_succ, ih]
    by_cases h : Even n
    · have ho : Odd (n + 1) := h.add_one
      have h' : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr ho
      rw [if_pos h, if_neg h', ho.neg_one_pow]
      norm_num
    · have ho : Odd n := Nat.not_even_iff_odd.mp h
      have he : Even (n + 1) := ho.add_one
      rw [if_neg h, if_pos he, he.neg_one_pow]
      norm_num

theorem main' : 
    ∀ (n : ℕ),
      (∀ q : ℤ, (q - 1) * projPoly n q = q ^ (n + 1) - 1) ∧
      projPoly n 1 = (n + 1 : ℤ) ∧
      projPoly n (-1) = if Even n then 1 else 0
    := by
  intro n
  exact ⟨pp_geom n, pp_one n, pp_neg n⟩

end OMA.MO393574

theorem OMA.solution : type_of% @OMA.S_mo_393574.main := by
  exact OMA.MO393574.main'
