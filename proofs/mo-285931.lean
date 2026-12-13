import OMAStatements.S_mo_285931
import Mathlib

namespace OMA.MO285931

open OMA.S_mo_285931

open OMA.S_mo_285931

theorem main' : 
    ∀ (α : Type), Finite α ↔ ∀ (s : Set α), s ⊂ Set.univ → IsEmpty (α ≃ s)
    := by
  intro α
  constructor
  · intro hfin s hs
    refine ⟨fun e => ?_⟩
    obtain ⟨a, _, ha⟩ := Set.exists_of_ssubset hs
    have hinj : Function.Injective (fun x : α => (e x : α)) :=
      fun x y hxy => e.injective (Subtype.ext hxy)
    obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj a
    have hb' : (e b : α) = a := hb
    exact ha (hb' ▸ (e b).2)
  · intro h
    by_contra hfin
    rw [not_finite_iff_infinite] at hfin
    obtain ⟨a⟩ := (inferInstance : Nonempty α)
    have hlt : Cardinal.mk ({a} : Set α) < Cardinal.mk α := by
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk α)
    have hc := Cardinal.mk_compl_of_infinite ({a} : Set α) hlt
    obtain ⟨e⟩ := Cardinal.eq.mp hc
    exact (h ({a}ᶜ) ⟨Set.subset_univ _, fun hsub => hsub (Set.mem_univ a) rfl⟩).elim e.symm

end OMA.MO285931

theorem OMA.solution : type_of% @OMA.S_mo_285931.main := by
  exact OMA.MO285931.main'
