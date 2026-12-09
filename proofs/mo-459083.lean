import OMAStatements.S_mo_459083
import Mathlib

namespace OMA.MO459083

theorem pow2mod (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

theorem inj3 {α : Type*} (f : Fin 3 → α) :
    Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact absurd (h e) (by decide)
    · exact absurd (h e) (by decide)
    · exact absurd (h e) (by decide)
  · rintro ⟨h01, h02, h12⟩ i j e
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd e h01
        | exact absurd e h02
        | exact absurd e h12
        | exact absurd e.symm h01
        | exact absurd e.symm h02
        | exact absurd e.symm h12

end OMA.MO459083

open OMA.S_mo_459083 OMA.MO459083 in
theorem OMA.solution : type_of% @OMA.S_mo_459083.main := by
  intro n hn
  rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5
  · show Function.Bijective
      (fun i : Fin 5 => ((([4, 6, 8, 12, 20] : List ℕ).getD i 0 : ℕ) : ZMod 5)) ↔ _
    exact iff_of_true (by decide) (by decide)
  · show Function.Bijective
      (fun i : Fin 6 => ((([5, 8, 16, 24, 120, 600] : List ℕ).getD i 0 : ℕ) : ZMod 6)) ↔ _
    exact iff_of_false (by decide) (by decide)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    show Function.Bijective
      (fun i : Fin 3 =>
        ((([m + 5 + 1, 2 * (m + 5), 2 ^ (m + 5)] : List ℕ).getD i 0 : ℕ) : ZMod 3)) ↔ _
    rw [Fintype.bijective_iff_injective_and_card]
    have hc : Fintype.card (Fin 3) = Fintype.card (ZMod 3) := by
      rw [ZMod.card, Fintype.card_fin]
    rw [inj3]
    show (((m + 5 + 1 : ℕ) : ZMod 3) ≠ ((2 * (m + 5) : ℕ) : ZMod 3) ∧
        ((m + 5 + 1 : ℕ) : ZMod 3) ≠ ((2 ^ (m + 5) : ℕ) : ZMod 3) ∧
        ((2 * (m + 5) : ℕ) : ZMod 3) ≠ ((2 ^ (m + 5) : ℕ) : ZMod 3)) ∧
      Fintype.card (Fin 3) = Fintype.card (ZMod 3) ↔ _
    simp only [hc, and_true, ne_eq, ZMod.natCast_eq_natCast_iff']
    have hP := pow2mod (m + 5)
    rw [hP]
    split_ifs with hpar <;> omega
