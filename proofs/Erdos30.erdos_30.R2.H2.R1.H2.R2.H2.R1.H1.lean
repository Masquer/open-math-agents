import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H2_R2_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R1.H2.R2.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  linarith
