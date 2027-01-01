import OMAStatements.S_mo_324214_c2
import Mathlib.Init

open OMA.S_mo_324214_c2

private theorem parallelogram (a b p h k : Point) :
    area a (shift (shift p h) k) b + area a p b =
      area a (shift p h) b + area a (shift p k) b ∧
    area a b (shift (shift p h) k) + area a b p =
      area a b (shift p h) + area a b (shift p k) := by
  unfold area shift
  dsimp only
  grind

theorem OMA.solution : type_of% @OMA.S_mo_324214_c2.main := by
  intro a b c h
  let r := (area a b c)⁻¹
  let T := fun (u v w : Rat) (p : Point) =>
    u + r * area a p c * (v-u) + r * area a b p * (w-u)
  have hd : r * area a b c = 1 := Rat.inv_mul_cancel _ h
  refine ⟨T, ?_, ?_, ?_⟩
  · intro u v w
    have h₁ : area a a c = 0 := by unfold area; grind
    have h₂ : area a b a = 0 := by unfold area; grind
    have h₃ : area a b b = 0 := by unfold area; grind
    have h₄ : area a c c = 0 := by unfold area; grind
    dsimp only [T]
    rw [h₁, h₂, h₃, h₄, hd]
    grind
  · intro s u v w i j k p
    dsimp only [T]
    grind
  · intro u v w p h k
    have ha := (parallelogram a c p h k).1
    have hb := (parallelogram a b p h k).2
    dsimp only [T]
    grind
