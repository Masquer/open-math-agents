import OMAStatements.S_mo_507073
import Mathlib

namespace OMA.MO507073

open OMA.S_mo_507073

open OMA.S_mo_507073

theorem main' : 
    ∀ (G : Type) [Group G] (H : Subgroup G),
      (∃! L : Subgroup G, L.Normal ∧ L ≤ H ∧ ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ L) ∧
      (H.normalCore.Normal ∧ H.normalCore ≤ H ∧
        ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore)
    := by
  intro G _ H
  have key : H.normalCore.Normal ∧ H.normalCore ≤ H ∧
      ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore :=
    ⟨Subgroup.normalCore_normal H, Subgroup.normalCore_le H,
      fun N hN hNH => (Subgroup.normal_le_normalCore (hN := hN)).mpr hNH⟩
  refine ⟨⟨H.normalCore, key, ?_⟩, key⟩
  rintro L ⟨hLn, hLH, hLmax⟩
  exact le_antisymm (key.2.2 L hLn hLH) (hLmax _ key.1 key.2.1)

end OMA.MO507073

theorem OMA.solution : type_of% @OMA.S_mo_507073.main := by
  exact OMA.MO507073.main'
