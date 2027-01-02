import OMAStatements.S_mo_393774_c2
import Mathlib.Init

open OMA.S_mo_393774_c2

private theorem conserved {A G u : Nat → Rat} {a b : Nat} {p j : Rat} (hab : a ≤ b)
    (ha : ∀ i, 0 < A i) (hg : flux A G p a b) (hu : flux A u j a b) :
    j * G b - p * u b = j * G a - p * u a := by
  induction b with
  | zero =>
    have h : a = 0 := by omega
    rw [h]
  | succ b ih =>
    by_cases he : a = b + 1
    · rw [he]
    have hl : a ≤ b := by omega
    have prev := ih hl (fun i hi h => hg i hi (by omega))
      (fun i hi h => hu i hi (by omega))
    have hg' := hg b hl (Nat.lt_succ_self b)
    have hu' := hu b hl (Nat.lt_succ_self b)
    have h0 : A b ≠ 0 := by have := ha b; grind
    have hm : A b * (j * (G (b + 1) - G b) - p * (u (b + 1) - u b)) = 0 := by
      rw [← hg', ← hu']
      grind
    have hd := (Rat.mul_eq_zero.mp hm).resolve_left h0
    grind

theorem OMA.solution : type_of% @OMA.S_mo_393774_c2.main := by
  intro a x b hax hxb A G u p q j ha h0 h1 hp hq hj hu
  have hL := conserved (u := u) (j := j) (Nat.le_of_lt hax) ha hp
    (fun i hi h => hu i hi (by omega))
  have hR := conserved (u := u) (j := j) (Nat.le_of_lt hxb) ha hq
    (fun i hi h => hu i (by omega) h)
  rw [h0] at hL
  rw [h1] at hR
  have h : u x = p * u a - q * u b := by grind
  refine ⟨h, ?_⟩
  constructor <;> intro <;> grind
