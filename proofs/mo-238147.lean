import OMAStatements.S_mo_238147
import Mathlib

namespace OMA.MO238147

open OMA.S_mo_238147

open OMA.S_mo_238147

open Finset
theorem main' : 
    ∀ (g n : ℕ), 3 ≤ g → ∀ s : Finset (Fin n), s.Nonempty →
    ((∃ d : Fin n → ℤ, (∑ i, d i) = 2*(g:ℤ)-2 ∧
      (∑ i, d i) + 2*((g:ℤ)-1) = 4*(g:ℤ)-4 ∧
      (∃ i, d i = -1) ∧ (¬ ∀ i, 2 ∣ d i) ∧
      (∀ i, coeff g (d i) < 0 ↔ i ∈ s)) ↔
      ∃ j : Fin n, j ∉ s)
    := by
  intro g n hg s hs
  have hc : ∀ d : ℤ, OMA.S_mo_238147.coeff g d < 0 ↔ d = -1 := by
    intro d
    have hp : (0 : ℤ) < 2 ^ (2 * g - 3) := by positivity
    unfold OMA.S_mo_238147.coeff
    constructor
    · intro h
      have h2 : d * (d + 2) < 0 := by
        by_contra hn
        exact absurd h (not_lt.mpr (mul_nonneg hp.le (not_lt.mp hn)))
      rcases lt_trichotomy d (-1) with h3 | h3 | h3
      · exact absurd h2 (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)))
      · exact h3
      · exact absurd h2 (not_lt.mpr (mul_nonneg (by omega) (by omega)))
    · rintro rfl
      have e : (-1 : ℤ) * (-1 + 2) = -1 := by norm_num
      rw [e]
      linarith
  have hg' : (3 : ℤ) ≤ g := by exact_mod_cast hg
  constructor
  · rintro ⟨d, hsum, -, -, -, hd⟩
    by_contra hno
    have hall : ∀ j, j ∈ s := fun j => Classical.byContradiction fun hj => hno ⟨j, hj⟩
    have hd1 : ∀ i, d i = -1 := fun i => (hc (d i)).mp ((hd i).mpr (hall i))
    have hs2 : (∑ i, d i) ≤ 0 := Finset.sum_nonpos (fun i _ => by rw [hd1 i]; norm_num)
    linarith
  · rintro ⟨j, hj⟩
    obtain ⟨i0, hi0⟩ := hs
    have e1 : (∑ i : Fin n, (if i ∈ s then (-1 : ℤ) else 0)) = -(s.card : ℤ) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have e2 : (∑ i : Fin n, (if i = j then (2 * (g : ℤ) - 2 + s.card) else 0)) = 2 * (g : ℤ) - 2 + s.card := by simp
    obtain ⟨d, hd⟩ : ∃ d : Fin n → ℤ, ∀ i, d i = (if i ∈ s then (-1 : ℤ) else 0) + (if i = j then (2 * (g : ℤ) - 2 + s.card) else 0) := ⟨fun i => (if i ∈ s then (-1 : ℤ) else 0) + (if i = j then (2 * (g : ℤ) - 2 + s.card) else 0), fun _ => rfl⟩
    have hsum : (∑ i : Fin n, d i) = 2 * (g : ℤ) - 2 := by
      simp only [hd]
      rw [Finset.sum_add_distrib, e1, e2]
      ring
    have v0 : ∀ i, i ∈ s → d i = -1 := by
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [hd, if_pos hi, if_neg hij, add_zero]
    refine ⟨d, hsum, by rw [hsum]; ring, ⟨i0, v0 i0 hi0⟩, fun h => ?_, fun i => ?_⟩
    · have h2 := h i0
      rw [v0 i0 hi0] at h2
      omega
    · rw [hc]
      constructor
      · intro h
        by_contra hi
        rw [hd, if_neg hi, zero_add] at h
        by_cases hij : i = j
        · rw [if_pos hij] at h
          omega
        · rw [if_neg hij] at h
          omega
      · intro hi
        exact v0 i hi

end OMA.MO238147

theorem OMA.solution : type_of% @OMA.S_mo_238147.main := by
  exact OMA.MO238147.main'
