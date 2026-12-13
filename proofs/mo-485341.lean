import OMAStatements.S_mo_485341
import Mathlib

namespace OMA.MO485341

open OMA.S_mo_485341

open OMA.S_mo_485341

theorem main' : ¬ (
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : DiscreteTopology X) (_ : Nontrivial X),
      Dense {f : X → X | Function.Bijective f}
   ) := by
  rintro ⟨X, _, _, _, hd⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hca : Continuous (fun g : X → X => g a) := continuous_apply a
  have hcb : Continuous (fun g : X → X => g b) := continuous_apply b
  have h1 : IsOpen ((fun g : X → X => g a) ⁻¹' ({a} : Set X)) :=
    hca.isOpen_preimage _ (isOpen_discrete ({a} : Set X))
  have h2 : IsOpen ((fun g : X → X => g b) ⁻¹' ({a} : Set X)) :=
    hcb.isOpen_preimage _ (isOpen_discrete ({a} : Set X))
  have hU : IsOpen {g : X → X | g a = a ∧ g b = a} := h1.inter h2
  obtain ⟨g, ⟨hga, hgb⟩, hinj, _⟩ := dense_iff_inter_open.mp hd _ hU ⟨fun _ => a, rfl, rfl⟩
  exact hab (hinj (hga.trans hgb.symm))

end OMA.MO485341

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485341.main) := by
  exact OMA.MO485341.main'
