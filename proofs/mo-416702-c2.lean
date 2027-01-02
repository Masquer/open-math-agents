import OMAStatements.S_mo_416702_c2
import Mathlib.Init

open OMA.S_mo_416702_c2

private theorem summand (ys : List Nat) (y : Nat) (hy : y ∈ ys) : y ≤ ys.sum := by
  induction ys with
  | nil => cases hy
  | cons a ts ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hy with e | h
    · omega
    · have := ih h
      omega

theorem OMA.solution : type_of% @OMA.S_mo_416702_c2.main := by
  intro d a b r s hd ha hab hs
  constructor
  · constructor
    · intro h
      simpa using (h 1 d [] (by decide) (by simp)).1
    · intro h m x ys _ he
      have hrd : r*d ≤ s := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
        rw [← Nat.mul_assoc]
        exact Nat.le_trans h (Nat.mul_le_mul_right s (Nat.sub_le b a))
      constructor
      · calc
          _ ≤ b*r*(d*m) := Nat.mul_le_mul_left (b*r) (by omega)
          _ = b*r*d*m := by rw [Nat.mul_assoc (b*r)]
          _ ≤ _ := Nat.mul_le_mul_right m h
      · intro y hy
        have := summand ys y hy
        calc
          _ ≤ r*(d*m) := Nat.mul_le_mul_left r (by omega)
          _ = r*d*m := (Nat.mul_assoc _ _ _).symm
          _ ≤ _ := Nat.mul_le_mul_right m hrd
  · constructor
    · intro h
      by_cases hr : r = 0
      · exact hr
      let m := b*s+1
      have t := (h m (d*m) [] (by unfold m; omega) (by simp)).1
      have u := Nat.le_mul_of_pos_left m hd
      have v := Nat.le_mul_of_pos_left (d*m) (show 0 < b by omega)
      have w := Nat.le_mul_of_pos_left (b*(d*m)+a) (show 0 < r by omega)
      unfold m at *
      omega
    · rintro rfl
      intro m x ys hm he
      simp
