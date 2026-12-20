import OMAStatements.S_mo_228310
import Mathlib

namespace OMA.MO228310

open OMA.S_mo_228310

open OMA.S_mo_228310

theorem main' : 
    ∀ (F V I : Type) [Field F] [AddCommGroup V] [Module F V]
      [FiniteDimensional F V] [Fintype I] (P : I → V →ₗ[F] V),
    Fintype.card I = Module.finrank F V →
    (∀ i, P i ≠ 0) → (∀ i x, P i (P i x) = P i x) →
    (∀ i j, i ≠ j → ∀ x, P i (P j x) = 0) →
    ∃ b : Module.Basis I F V, ∀ (T : V →ₗ[F] V),
      (∀ i x, P i (T x) = T (P i x)) →
      ∀ i, ∃ c : F, T (b i) = c • b i
    := by
  intro F V I _ _ _ _ _ P hcard hne hidem horth
  have hex : ∀ i, ∃ v : V, v ≠ 0 ∧ P i v = v := by
    intro i
    by_contra hcon
    apply hne i
    ext x
    by_contra hx
    exact hcon ⟨P i x, hx, hidem i x⟩
  choose v hv0 hPv using hex
  have hPij : ∀ i j, i ≠ j → P i (v j) = 0 := by
    intro i j hij
    rw [← hPv j]
    exact horth i j hij (v j)
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (P i) hg
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h1
    · rw [map_smul, hPv i] at h1
      exact (smul_eq_zero.mp h1).resolve_right (hv0 i)
    · intro j _ hji
      rw [map_smul, hPij i j (Ne.symm hji), smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  obtain ⟨bas, hbas⟩ : ∃ bas : Module.Basis I F V, ∀ j, bas j = v j := ⟨Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge, fun j => Module.Basis.mk_apply hli _ j⟩
  refine ⟨bas, ?_⟩
  intro T hT i
  refine ⟨bas.repr (T (bas i)) i, ?_⟩
  have h4 : P i (bas i) = bas i := by
    rw [hbas i, hPv i]
  have h2 : P i (T (bas i)) = T (bas i) := by
    rw [hT i (bas i), h4]
  have h3 := congrArg (P i) (bas.sum_repr (T (bas i)))
  rw [map_sum, Finset.sum_eq_single i, h2] at h3
  · rw [map_smul, h4] at h3
    exact h3.symm
  · intro j _ hji
    rw [map_smul, hbas j, hPij i j (Ne.symm hji), smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end OMA.MO228310

theorem OMA.solution : type_of% @OMA.S_mo_228310.main := by
  exact OMA.MO228310.main'
