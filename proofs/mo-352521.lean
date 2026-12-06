import OMAStatements.S_mo_352521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hcard hv hconn
  obtain ⟨v, hv⟩ := hv
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact hw rfl
  | cons h _ =>
    have hmem := (G.mem_neighborFinset v _).mpr h
    have hc : (G.neighborFinset v).card = 0 := hv
    rw [Finset.card_eq_zero] at hc
    rw [hc] at hmem
    simp at hmem
