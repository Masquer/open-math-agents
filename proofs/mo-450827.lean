import OMAStatements.S_mo_450827
import Mathlib

namespace OMA.MO450827

open OMA.S_mo_450827

open OMA.S_mo_450827

theorem main' : 
    ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A]
      (I : Ideal A) (p : A →ₐ[k] k),
      RingHom.ker p.toRingHom = I →
      (∀ x ∈ I, IsNilpotent x) →
        ∃ hloc : IsLocalRing A, @IsLocalRing.maximalIdeal A _ hloc = I
    := by
  intro k A _ _ _ I p hker hnil
  have hmem : ∀ x : A, x ∈ I ↔ p x = 0 := by
    intro x
    rw [← hker]
    exact RingHom.mem_ker
  have hunit : ∀ a : A, p a ≠ 0 → IsUnit a := by
    intro a ha
    have h1 : p (a - algebraMap k A (p a)) = 0 := by
      rw [map_sub, AlgHom.commutes]
      exact sub_self (p a)
    have h2 : IsNilpotent (a - algebraMap k A (p a)) := hnil _ ((hmem _).mpr h1)
    have h3 : IsUnit (algebraMap k A (p a)) := (IsUnit.mk0 (p a) ha).map (algebraMap k A)
    have h5 := h2.isUnit_add_right_of_commute h3 (Commute.all _ _)
    rwa [sub_add_cancel] at h5
  have hnon : ∀ a : A, IsUnit a → p a ≠ 0 := fun a hu => (hu.map p).ne_zero
  have hnt : Nontrivial A := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    have h := congrArg p h10
    rw [map_one, map_zero] at h
    exact one_ne_zero h
  have hloc : IsLocalRing A :=
    { toNontrivial := hnt
      isUnit_or_isUnit_of_add_one := by
        intro a b hab
        by_cases ha : p a = 0
        · right
          apply hunit
          intro hb
          have h := congrArg p hab
          rw [map_add, ha, hb, add_zero, map_one] at h
          exact zero_ne_one h
        · exact Or.inl (hunit a ha) }
  refine ⟨hloc, ?_⟩
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hmem]
  constructor
  · intro h
    by_contra hx
    exact h (hunit x hx)
  · intro h hu
    exact hnon x hu h

end OMA.MO450827

theorem OMA.solution : type_of% @OMA.S_mo_450827.main := by
  exact OMA.MO450827.main'
