import OMAReductions.R_Erdos311_erdos_311_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos311.erdos_311.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos311_erdos_311_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0 v1
  intro hh0
  intro hh1
  intro hh2
  exfalso
  try clear hh1
  try clear v0
  try clear v1
  linarith
