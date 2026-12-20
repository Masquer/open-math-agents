import OMAStatements.S_mo_345725
import Mathlib

namespace OMA.MO345725

open OMA.S_mo_345725

open OMA.S_mo_345725

theorem main' : 
    Module.FaithfullyFlat ℚ ℝ ∧ Nonempty (ℝ →ₐ[ℚ] ℝ) ∧
    ∀ (B : Type) [CommRing B] [Nontrivial B] [Algebra ℚ B] [Algebra.FiniteType ℚ B],
      ¬ Nonempty (ℝ →ₐ[ℚ] B)
    := by
  refine ⟨inferInstance, ⟨AlgHom.id ℚ ℝ⟩, ?_⟩
  rintro B _ _ _ _ ⟨φ⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  have hfin : Module.Finite ℚ (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (B ⧸ m)
  have hcount : Countable (B ⧸ m) := (Module.finBasis ℚ (B ⧸ m)).equivFun.injective.countable
  have hinj : Function.Injective ((Ideal.Quotient.mk m).comp (φ : ℝ →+* B)) := RingHom.injective _
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hinj.countable)

end OMA.MO345725

theorem OMA.solution : type_of% @OMA.S_mo_345725.main := by
  exact OMA.MO345725.main'
