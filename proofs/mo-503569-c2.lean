import OMAStatements.S_mo_503569_c2
import Mathlib

namespace W4P503569

open Polynomial

theorem fixed_of_finiteIndex (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
    (hG : ∀ y : K, (∀ g : K ≃ₐ[k] K, g y = y) → y ∈ Set.range (algebraMap k K))
    (H : Subgroup (K ≃ₐ[k] K)) (hH : H.FiniteIndex)
    (y : K) (hy : ∀ h ∈ H, h y = y) : y ∈ Set.range (algebraMap k K) := by
  classical
  -- the orbit of `y` is finite
  have hle : H ≤ MulAction.stabilizer (K ≃ₐ[k] K) y := fun h hh => by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hy h hh
  have := Subgroup.finiteIndex_of_le hle
  have hfin : (MulAction.orbit (K ≃ₐ[k] K) y).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer _ y).symm)
  set s := hfin.toFinset with hs
  have hmem : ∀ z, z ∈ s ↔ ∃ g : K ≃ₐ[k] K, g y = z := by
    intro z
    rw [hs, Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    simp only [AlgEquiv.smul_def]
  set p : K[X] := ∏ z ∈ s, (X - C z) with hp
  -- every automorphism fixes `p`
  have hinv : ∀ g : K ≃ₐ[k] K, p.map (g : K →+* K) = p := by
    intro g
    rw [hp, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_nbij' (fun z => g z) (fun z => g.symm z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨h, rfl⟩ := (hmem z).mp hz
      exact (hmem _).mpr ⟨h.trans g, rfl⟩
    · intro z hz
      obtain ⟨h, rfl⟩ := (hmem z).mp hz
      exact (hmem _).mpr ⟨h.trans g.symm, rfl⟩
    · intro z _; simp
    · intro z _; simp
    · intro z _; rfl
  have hcoeff : ∀ n, p.coeff n ∈ Set.range (algebraMap k K) := by
    intro n
    refine hG _ fun g => ?_
    have := congrArg (fun q => q.coeff n) (hinv g)
    simpa [coeff_map] using this
  have hmon : p.Monic := monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  obtain ⟨q, hq, -, hqm⟩ :=
    lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts p).mpr hcoeff) hmon
  have hys : y ∈ s := (hmem y).mpr ⟨1, rfl⟩
  have hint : IsIntegral k y := by
    refine ⟨q, hqm, ?_⟩
    rw [eval₂_eq_eval_map, hq, hp, eval_prod]
    exact Finset.prod_eq_zero hys (by simp)
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  exact minpoly.mem_range_of_degree_eq_one k y hdeg

end W4P503569

theorem OMA.solution : type_of% @OMA.S_mo_503569_c2.main := by
  intro k K _ _ _ _ hG H hH y hy
  exact W4P503569.fixed_of_finiteIndex k K hG H hH y hy
