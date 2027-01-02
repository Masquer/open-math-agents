import OMAStatements.S_mo_402958_c2
import Mathlib.Tactic

open OMA.S_mo_402958_c2

theorem OMA.solution : type_of% @OMA.S_mo_402958_c2.main := by
  intro xs a _ hpos hsum
  have terms : ∀ ys : List Rat, (∀ x ∈ ys, 0 < a + x) →
      inverseTrace a ys * ((a + 1) * (a + 1)) =
        size ys * (a + 1) + (size ys - total (fun x => x) ys) + excess a ys ∧
      0 ≤ excess a ys := by
    intro ys
    induction ys with
    | nil =>
      intro _
      simp [inverseTrace, size, excess, total]
    | cons x ys ih =>
      intro hp
      have hx := hp x (List.mem_cons_self)
      obtain ⟨heq, hnonneg⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem x hy))
      have hterm : (1 / (a + x)) * ((a + 1) * (a + 1)) =
          (a + 1) + (1 - x) + (1 - x) * (1 - x) * (1 / (a + x)) := by
        field_simp [ne_of_gt hx] <;> ring
      constructor
      · simp only [inverseTrace, size, excess, total] at heq ⊢
        rw [add_mul, hterm, heq]
        ring
      · change 0 ≤ (1 - x) * (1 - x) * (1 / (a + x)) + excess a ys
        exact add_nonneg (mul_nonneg (mul_self_nonneg _) (div_nonneg zero_le_one hx.le)) hnonneg
  obtain ⟨heq, hnonneg⟩ := terms xs hpos
  rw [hsum, sub_self, add_zero] at heq
  exact ⟨heq, heq.symm ▸ le_add_of_nonneg_right hnonneg⟩
