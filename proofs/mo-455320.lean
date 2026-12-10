import OMAStatements.S_mo_455320
import Mathlib

namespace OMA.MO455320

open OMA.S_mo_455320

/-- The reader monad on `Bool`. -/
def Rd (α : Type) : Type := Bool → α

instance instRd : Monad Rd where
  pure a := fun _ => a
  bind x f := fun r => f (x r) r

theorem lawful : LawfulMonad Rd :=
  LawfulMonad.mk' (m := Rd)
    (id_map := fun _ => rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun _ _ _ => rfl)

theorem main' :
    ∃ (M : Type → Type) (inst : Monad M), @LawfulMonad M inst ∧
      ∃ (A B : Type) (R : A → M B), @KlEpi M inst A B R ∧ ¬ (∀ b : B, ∃ a : A, R a = pure b) := by
  refine ⟨Rd, instRd, lawful, Bool, Bool, fun a => (fun r => Bool.xor a r : Bool → Bool), ?_, ?_⟩
  · intro C S T h
    funext b
    apply funext
    intro r
    have h1 := congrFun (congrFun h (Bool.xor b r)) r
    have e : Bool.xor (Bool.xor b r) r = b := by cases b <;> cases r <;> rfl
    change S (Bool.xor (Bool.xor b r) r) r = T (Bool.xor (Bool.xor b r) r) r at h1
    rw [e] at h1
    exact h1
  · intro h
    obtain ⟨a, ha⟩ := h true
    have h0 := congrFun ha false
    have h1 := congrFun ha true
    change Bool.xor a false = true at h0
    change Bool.xor a true = true at h1
    cases a
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)

end OMA.MO455320

theorem OMA.solution : type_of% @OMA.S_mo_455320.main := by
  exact OMA.MO455320.main'
