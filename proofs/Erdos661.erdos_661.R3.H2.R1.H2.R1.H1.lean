import OMAReductions.R_Erdos661_erdos_661_R3_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R3_H2_R1_H2_R1.H1 := by
  intro ε hneg hnn
  exact (hnn hneg).elim
