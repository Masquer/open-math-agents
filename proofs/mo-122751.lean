import OMAStatements.S_mo_122751
import Mathlib

namespace OMA.MO122751

open OMA.S_mo_122751

open OMA.S_mo_122751

theorem main' : 
    (∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (f : A →ₗ[k] B) (g : B →ₗ[k] A), Function.Exact f g → Subsingleton A → Subsingleton B) ∧
    (∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (f : A →ₗ[k] B) (g : B →ₗ[k] A), Function.Exact f g → FiniteDimensional k A →
        FiniteDimensional k B ∧ Module.finrank k B ≤ 2 * Module.finrank k A) ∧
    (∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (f : A →ₗ[k] B) (g : B →ₗ[k] A), Function.Exact f g → Function.Injective f →
        Function.Surjective g → Nonempty (B ≃ₗ[k] A × A))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A B _ _ _ _ _ f g hex hA
    have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hex
    have h0 : ∀ b : B, b = 0 := by
      intro b
      have hb : b ∈ LinearMap.ker g := LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
      rw [hker] at hb
      obtain ⟨a, rfl⟩ := hb
      rw [Subsingleton.elim a 0, map_zero]
    exact ⟨fun x y => by rw [h0 x, h0 y]⟩
  · intro k A B _ _ _ _ _ f g hex hfin
    have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hex
    have hB : Module.Finite k B := by
      rw [← Module.rank_lt_aleph0_iff, ← LinearMap.rank_range_add_rank_ker g, hker]
      exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 k _) (Module.rank_lt_aleph0 k _)
    refine ⟨hB, ?_⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    have h2 : Module.finrank k (LinearMap.range g) ≤ Module.finrank k A := Submodule.finrank_le _
    have h3 : Module.finrank k (LinearMap.ker g) ≤ Module.finrank k A := by
      rw [hker]
      exact LinearMap.finrank_range_le f
    omega
  · intro k A B _ _ _ _ _ f g hex hf hg
    have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hex
    apply nonempty_linearEquiv_of_rank_eq
    rw [rank_prod', ← LinearMap.rank_range_add_rank_ker g, hker, rank_range_of_surjective g hg,
      rank_range_of_injective f hf]

end OMA.MO122751

theorem OMA.solution : type_of% @OMA.S_mo_122751.main := by
  exact OMA.MO122751.main'
