import OMAStatements.S_mo_198920
import Mathlib

namespace OMA.MO198920

open OMA.S_mo_198920

open OMA.S_mo_198920

open scoped commutatorElement

theorem main' : 
    (∀ (A B C : Type) [Group A] [Group B] [Group C] [Subsingleton C]
        (α : A →* B) (β : B →* C),
      IsFast α β ↔ ∀ a : A, α a = 1) ∧
    (∀ (A B C : Type) [Group A] [Group B] [Group C] [Subsingleton A]
        (α : A →* B) (β : B →* C),
      IsSlow α β ↔ ∀ b : B, β b = 1) ∧
    (∃ (A B : Type) (_ : Group A) (_ : Group B) (α : A →* B),
      IsFast (Abelianization.map α) (1 : Abelianization B →* Unit) ∧
      ¬ IsFast α (1 : B →* Unit))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C _ _ _ _ α β
    constructor
    · intro h a
      have h1 : a ∈ (β.comp α).ker := MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
      have h2 : (β.comp α).ker = α.ker := h
      rw [h2] at h1
      exact MonoidHom.mem_ker.mp h1
    · intro h
      show (β.comp α).ker = α.ker
      ext a
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact ⟨fun _ => h a, fun _ => Subsingleton.elim _ _⟩
  · intro A B C _ _ _ _ α β
    constructor
    · intro h b
      have h2 : (β.comp α).range = β.range := h
      have h1 : β b ∈ (β.comp α).range := by
        rw [h2]
        exact ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := h1
      rw [← ha, Subsingleton.elim a 1]
      exact map_one _
    · intro h
      show (β.comp α).range = β.range
      ext c
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨α a, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨1, by simp [h b]⟩
  · refine ⟨↥(commutator (Equiv.Perm (Fin 3))), Equiv.Perm (Fin 3), inferInstance, inferInstance,
      (commutator (Equiv.Perm (Fin 3))).subtype, ?_, ?_⟩
    · show ((1 : Abelianization (Equiv.Perm (Fin 3)) →* Unit).comp
          (Abelianization.map (commutator (Equiv.Perm (Fin 3))).subtype)).ker =
        (Abelianization.map (commutator (Equiv.Perm (Fin 3))).subtype).ker
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      show Abelianization.map (commutator (Equiv.Perm (Fin 3))).subtype (Abelianization.of a) = 1
      rw [Abelianization.map_of]
      exact (QuotientGroup.eq_one_iff _).mpr a.2
    · intro h
      have h2 : ((1 : Equiv.Perm (Fin 3) →* Unit).comp (commutator (Equiv.Perm (Fin 3))).subtype).ker =
          (commutator (Equiv.Perm (Fin 3))).subtype.ker := h
      obtain ⟨c, hc, hc0⟩ : ∃ c : Equiv.Perm (Fin 3), c ∈ commutator (Equiv.Perm (Fin 3)) ∧ c 0 ≠ 0 :=
        ⟨⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), by decide⟩
      have h1 : (⟨c, hc⟩ : commutator (Equiv.Perm (Fin 3))) ∈
          ((1 : Equiv.Perm (Fin 3) →* Unit).comp (commutator (Equiv.Perm (Fin 3))).subtype).ker :=
        MonoidHom.mem_ker.mpr rfl
      rw [h2] at h1
      have h3 : c = 1 := MonoidHom.mem_ker.mp h1
      have h4 : c 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h3
      exact hc0 h4

end OMA.MO198920

theorem OMA.solution : type_of% @OMA.S_mo_198920.main := by
  exact OMA.MO198920.main'
