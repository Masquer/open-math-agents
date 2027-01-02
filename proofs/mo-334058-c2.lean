import OMAStatements.S_mo_334058_c2
import Mathlib.Init

open OMA.S_mo_334058_c2

private theorem lower (x r : Int) (hr : 0 < r) :
    0 ≤ x*x*r ∧ (x ≠ 0 → r ≤ x*x*r) := by
  by_cases hx : x = 0
  · simp [hx]
  have h : 0 < x*x := by
    by_cases p : 0 < x
    · exact Int.mul_pos p p
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  have he := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x*x by omega) (show 0 ≤ r by omega)
  rw [Int.one_mul] at he
  omega

private theorem zeroL2 : L2 (0,0,0) := by
  exact ⟨0, fun r _ => by simp [mass15]⟩

theorem OMA.solution : type_of% @OMA.S_mo_334058_c2.main := by
  intro a b c
  have h : D (D (a,b,c)) = (0,0,0) ↔ c = 0 := by
    simp [D]
    <;> omega
  refine ⟨h, fun hc => ?_⟩
  rw [h.mpr hc, hc]
  refine ⟨zeroL2, ?_⟩
  constructor
  · rintro ⟨B, hb⟩
    let r := B.natAbs + (1:Int)
    have hr : 0 < r := by unfold r; omega
    have hB : B < r := by unfold r; omega
    have hu := hb r hr
    simp only [mass15, Int.mul_zero, Int.zero_mul, Int.add_zero] at hu
    have ht := lower r r hr
    have ha := lower a r hr
    have h3 : 0 < r*r*r := Int.mul_pos (Int.mul_pos hr hr) hr
    have hs := lower b (r*r*r) h3
    omega
  · rintro ⟨rfl, rfl⟩
    exact zeroL2
