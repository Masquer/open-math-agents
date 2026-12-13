import OMAStatements.S_mo_271075
import Mathlib

namespace OMA.MO271075

open OMA.S_mo_271075

open OMA.S_mo_271075

theorem main' : 
    ∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A] (F : ℕ → Submodule k A),
      Monotone F →
      (1 : A) ∈ F 0 →
      (∀ m n : ℕ, ∀ a ∈ F m, ∀ b ∈ F n, a * b ∈ F (m + n)) →
      ∃ R : Subalgebra k (Polynomial A),
        (∀ p : Polynomial A, p ∈ R ↔ ∀ n : ℕ, p.coeff n ∈ F n) ∧
        Polynomial.X ∈ R ∧
        (∀ (n : ℕ) (a : A), a ∈ F n → ∃ p : Polynomial A, p ∈ R ∧ p.eval 1 = a)
    := by
  intro k A _ _ _ F hmono h1 hmul
  obtain ⟨R, hR⟩ : ∃ R : Subalgebra k (Polynomial A),
      ∀ p : Polynomial A, p ∈ R ↔ ∀ n : ℕ, p.coeff n ∈ F n :=
    ⟨{ carrier := {p : Polynomial A | ∀ n : ℕ, p.coeff n ∈ F n}
       mul_mem' := by
         intro p q hp hq n
         rw [Polynomial.coeff_mul]
         refine Submodule.sum_mem _ (fun x hx => ?_)
         have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
         rw [← hx']
         exact hmul _ _ _ (hp _) _ (hq _)
       one_mem' := by
         intro n
         rw [Polynomial.coeff_one]
         split_ifs with h
         · rw [h]
           exact h1
         · exact Submodule.zero_mem _
       add_mem' := by
         intro p q hp hq n
         rw [Polynomial.coeff_add]
         exact Submodule.add_mem _ (hp n) (hq n)
       zero_mem' := by
         intro n
         rw [Polynomial.coeff_zero]
         exact Submodule.zero_mem _
       algebraMap_mem' := by
         intro r n
         rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
         split_ifs with h
         · rw [h, Algebra.algebraMap_eq_smul_one]
           exact Submodule.smul_mem _ r h1
         · exact Submodule.zero_mem _ }, fun p => Iff.rfl⟩
  refine ⟨R, hR, (hR _).mpr ?_, ?_⟩
  · intro n
    rw [Polynomial.coeff_X]
    split_ifs with h
    · rw [← h]
      exact hmono (Nat.zero_le 1) h1
    · exact Submodule.zero_mem _
  · intro n a ha
    refine ⟨Polynomial.monomial n a, (hR _).mpr ?_, by simp⟩
    intro m
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · rw [← h]
      exact ha
    · exact Submodule.zero_mem _

end OMA.MO271075

theorem OMA.solution : type_of% @OMA.S_mo_271075.main := by
  exact OMA.MO271075.main'
