import OMAReductions.R_Green68_green_68_R1_H2_R2_H2_R1_H2_R1

-- Step Green68.green_68.R1.H2.R2.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Green68_green_68_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  exfalso
  try clear hh1
  try clear v0
  linarith
