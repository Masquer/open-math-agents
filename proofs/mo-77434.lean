import OMAStatements.S_mo_77434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hleft hright h₁ h₂
  have key : OMA.S_mo_77434.crossBlock x y z w c s u v
      = (u ^ 2 + v ^ 2) * ((c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)) := by
    unfold OMA.S_mo_77434.crossBlock
    ring
  simp only [h₁, h₂, key, hleft, hright]
  ring
