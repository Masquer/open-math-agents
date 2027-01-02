import OMAReductions.R_Erdos86_erdos_86_R3_H2_R1_H2_R1_H2_R1

-- Step Erdos86.erdos_86.R3.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  exfalso
  try clear hh1
  try clear v0
  linarith
