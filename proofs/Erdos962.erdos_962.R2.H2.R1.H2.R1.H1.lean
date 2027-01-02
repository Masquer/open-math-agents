import OMAReductions.R_Erdos962_erdos_962_R2_H2_R1_H2_R1
import Mathlib

open Filter Real Finset
open scoped Classical Topology

/- Credit: @jeonbik -/

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R2_H2_R1_H2_R1.H1 := by
  intro ε hε hε'
  exact (hε' hε).elim
