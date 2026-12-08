import OMAStatements.S_mo_408345
import Mathlib

open OMA.S_mo_408345 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_408345.main := by
  intro C D _ _ F U adj
  refine ⟨?_, ?_⟩
  · intro A A' B B' i r j s
    rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm]
    exact ((adj.homEquiv A B').symm.apply_eq_iff_eq).symm
  · constructor
    · intro hF X
      refine ⟨fun {Z} g h hgh => hF g h ?_⟩
      apply (adj.homEquiv Z (F.obj X)).injective
      rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.unit_naturality, adj.unit_naturality]
      exact hgh
    · intro hmono X Y f g hfg
      haveI := hmono Y
      rw [← cancel_mono (adj.unit.app Y), ← adj.unit_naturality f, ← adj.unit_naturality g, hfg]
