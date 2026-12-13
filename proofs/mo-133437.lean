import OMAStatements.S_mo_133437
import Mathlib

namespace OMA.MO133437

open OMA.S_mo_133437

open OMA.S_mo_133437

theorem fin_notin (ν : Ultrafilter ℕ) (hν : ∀ n : ℕ, ({n} : Set ℕ) ∉ ν) (S : Set ℕ)
    (hS : S.Finite) : S ∉ ν := by
  intro hmem
  obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hS hmem
  subst hx
  exact hν x (Ultrafilter.mem_pure.mpr rfl)

theorem main' : 
    ∀ (ω ω' : Ultrafilter ℕ),
    (∀ n : ℕ, ({n} : Set ℕ) ∉ ω) →
    (∀ n : ℕ, ({n} : Set ℕ) ∉ ω') →
    ∃ U : Ultrafilter (ℕ × ℕ),
      (∀ A : Set (ℕ × ℕ), A ∈ U ↔ {k : ℕ | {n : ℕ | (k, n) ∈ A} ∈ ω'} ∈ ω) ∧
      (∀ F : Set (ℕ × ℕ), F.Finite → F ∉ U)
    := by
  intro ω ω' _ hω'
  refine ⟨ω.bind (fun k => ω'.map (fun n => (k, n))), fun A => Iff.rfl, ?_⟩
  intro F hF hmem
  have hmem' : {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} ∈ ω := hmem
  have hempty : {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    apply fin_notin ω' hω'
    exact Set.Finite.preimage (f := fun n : ℕ => (k, n)) (fun a _ b _ hab => (Prod.mk.inj hab).2) hF
  rw [hempty] at hmem'
  exact (Ultrafilter.nonempty_of_mem hmem').ne_empty rfl

end OMA.MO133437

theorem OMA.solution : type_of% @OMA.S_mo_133437.main := by
  exact OMA.MO133437.main'
