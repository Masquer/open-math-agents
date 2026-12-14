import OMAStatements.S_mo_104268
import Mathlib

namespace OMA.MO104268

open OMA.S_mo_104268

open OMA.S_mo_104268

theorem main' : 
    ∀ {G : Type} [Group G] (V W : FDRep ℂ G),
      (∀ H : Subgroup G, IsCyclic H → ∀ h ∈ H, V.character h = W.character h) →
      V.character = W.character
    := by
  intro G _ V W h
  funext g
  exact h (Subgroup.zpowers g) inferInstance g (Subgroup.mem_zpowers g)

end OMA.MO104268

theorem OMA.solution : type_of% @OMA.S_mo_104268.main := by
  exact OMA.MO104268.main'
