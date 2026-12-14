import OMAStatements.S_mo_508381
import Mathlib

namespace OMA.MO508381

open OMA.S_mo_508381

open OMA.S_mo_508381

theorem main' : 
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 →
      ∀ (u v : V) (p : G.Walk u v), ¬ p.IsEulerian
    := by
  intro V _ _ _ G _ hreg u v p hp
  have h1 : ∀ x : V, x = u ∨ x = v := by
    intro x
    have h2 := hp.even_degree_iff (x := x)
    have h3 : ¬ Even (G.degree x) := by
      rw [hreg x]
      decide
    by_contra hc
    apply h3
    apply h2.mpr
    intro _
    constructor
    · intro hxu
      exact hc (Or.inl hxu)
    · intro hxv
      exact hc (Or.inr hxv)
  have hsub : (Finset.univ : Finset V) ⊆ {u, v} := by
    intro x _
    rcases h1 x with h | h
    · rw [h]
      exact Finset.mem_insert_self u {v}
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hcard : Fintype.card V ≤ 2 := by
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ ({u, v} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hdeg := G.degree_lt_card_verts u
  rw [hreg u] at hdeg
  omega

end OMA.MO508381

theorem OMA.solution : type_of% @OMA.S_mo_508381.main := by
  exact OMA.MO508381.main'
