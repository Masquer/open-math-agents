import OMAStatements.S_mo_366566
import Mathlib

namespace OMA.MO366566

open OMA.S_mo_366566

open OMA.S_mo_366566

theorem main' : 
    ∀ (M : Type) (zero : M) (succ : M → M) (lt : M → M → Prop),
      (∀ x : M, ¬ lt x zero) →
      (∀ x y : M, lt x (succ y) ↔ lt x y ∨ x = y) →
      ∀ (N : Nat) (P : M → Prop),
        P zero →
        (∀ x : M, P x → P (succ x)) →
        ∀ x : M, lt x (numeral zero succ N) → P x
    := by
  intro M zero succ lt h0 hs N P hz hsucc
  have hnum : ∀ n : ℕ, P (numeral zero succ n) := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih => exact hsucc _ ih
  induction N with
  | zero =>
    intro x hx
    exact absurd hx (h0 x)
  | succ n ih =>
    intro x hx
    have hx' : lt x (succ (numeral zero succ n)) := hx
    rcases (hs x _).mp hx' with h | h
    · exact ih x h
    · rw [h]
      exact hnum n

end OMA.MO366566

theorem OMA.solution : type_of% @OMA.S_mo_366566.main := by
  exact OMA.MO366566.main'
