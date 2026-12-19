import OMAStatements.S_mo_375533
import Mathlib

namespace OMA.MO375533

open OMA.S_mo_375533

open OMA.S_mo_375533

theorem main' : 
    ∀ (G : Type) [Group G] (α : Type) [MulAction G α] (x : α) (g : G),
    (g ∈ MulAction.stabilizer G x ↔ g • x = x) ∧ (1 : G) ∈ MulAction.stabilizer G x
    := by
  intro G _ α _ x g
  exact ⟨MulAction.mem_stabilizer_iff, one_mem _⟩

end OMA.MO375533

theorem OMA.solution : type_of% @OMA.S_mo_375533.main := by
  exact OMA.MO375533.main'
