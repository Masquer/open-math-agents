import OMAStatements.S_mo_77039
import Mathlib

namespace OMA.MO77039

open OMA.S_mo_77039

open OMA.S_mo_77039

theorem main' : 
    (∀ (G : Type) [Group G], (∀ x : G, x * x = 1) → ∀ x y : G, x * y = y * x) ∧
    (∀ (A : Type) [AddCommGroup A], (∀ x : A, x + x = 0) → Nonempty (Module (ZMod 2) A))
    := by
  constructor
  · intro G _ h x y
    have hinv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_left (h z)
    calc x * y = (x * y)⁻¹ := (hinv _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]
  · intro A _ h
    exact ⟨AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact h x)⟩

end OMA.MO77039

theorem OMA.solution : type_of% @OMA.S_mo_77039.main := by
  exact OMA.MO77039.main'
