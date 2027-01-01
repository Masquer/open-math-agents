import OMAStatements.S_mo_446718_c2
import Mathlib.Init

open OMA.S_mo_446718_c2

private theorem splitUnit (d : Nat) (hd : 0 < d) :
    1 / ((d*(d+1) : Nat) : Rat) + 1 / ((d+1 : Nat) : Rat) = 1 / (d : Rat) := by
  have hn : (d : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hd)
  have hp : ((d+1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  have hm : ((d*(d+1) : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos hd (by omega)))
  have h₁ := Rat.div_mul_cancel (a := 1) hn
  have h₂ := Rat.div_mul_cancel (a := 1) hp
  have h₃ := Rat.div_mul_cancel (a := 1) hm
  simp only [Rat.natCast_mul, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h₂ h₃ ⊢
  grind

private theorem families (k : Nat) :
    ∃ d ds, 6 ≤ d ∧ 3 ∈ ds ∧ E (k+3) (d :: ds) := by
  induction k with
  | zero =>
    refine ⟨6, [3,2], by decide, by decide, ?_⟩
    exact ⟨rfl, by decide, by simp, by decide +kernel⟩
  | succ k ih =>
    obtain ⟨d, ds, hd, h₃, hl, ho, hp, he⟩ := ih
    have hlt : d+1 < d*(d+1) := by
      have := Nat.mul_le_mul_right (d+1) (show 2 ≤ d by omega)
      omega
    refine ⟨d*(d+1), (d+1) :: ds, by omega, List.mem_cons_of_mem _ h₃, ?_⟩
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp ho
    refine ⟨by simp only [List.length_cons] at hl ⊢; omega, ?_, ?_, ?_⟩
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, h₂⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := h₁ i h
          omega
      · intro i hi
        have := h₁ i hi
        omega
    · intro i hi
      rcases List.mem_cons.mp hi with h | h
      · omega
      rcases List.mem_cons.mp h with h | h
      · omega
      exact hp i (List.mem_cons_of_mem _ h)
    · rw [reciprocalSum, reciprocalSum, ← Rat.add_assoc, splitUnit d (by omega)]
      exact he

theorem OMA.solution : type_of% @OMA.S_mo_446718_c2.main := by
  intro n hn
  obtain ⟨d, ds, _, h₃, h⟩ := families (n-3)
  rw [Nat.sub_add_cancel hn] at h
  refine ⟨fun _ hs => hs.1, d :: ds, h, ?_⟩
  intro hs
  have bad := (hs.2 3 (List.mem_cons_of_mem _ h₃)).2 2 (by decide)
  omega
