import OMAStatements.S_mo_140983
import Mathlib

namespace OMA.MO140983

open MvPolynomial

theorem exists_orth (p : Fin 3 → (Fin 4 → ℂ)) :
    ∃ c : Fin 4 → ℂ, c ≠ 0 ∧ ∀ j : Fin 3, ∑ i, p j i * c i = 0 := by
  have hker : LinearMap.ker (Matrix.mulVecLin (Matrix.of p)) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    norm_num
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c, hc0, fun j => ?_⟩
  have h := congrFun (LinearMap.mem_ker.mp hc) j
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h

noncomputable def lin (c : Fin 4 → ℂ) : MvPolynomial (Fin 4) ℂ := ∑ i, C (c i) * X i

theorem lin_hom (c : Fin 4 → ℂ) : (lin c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X (c i) i)

theorem lin_ne_zero (c : Fin 4 → ℂ) (hc : c ≠ 0) : lin c ≠ 0 := by
  intro h
  apply hc
  funext i
  have h2 := congrArg (MvPolynomial.eval (fun k : Fin 4 => if k = i then (1 : ℂ) else 0)) h
  unfold lin at h2
  simp only [map_sum, map_mul, eval_C, eval_X, map_zero] at h2
  rw [Finset.sum_eq_single i] at h2
  · rw [if_pos rfl, mul_one] at h2
    exact h2
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

theorem shift (c : Fin 4 → ℂ) (q : Fin 4 → ℂ) (h : ∑ i, q i * c i = 0) :
    aeval (fun i => (X i + C (q i) : MvPolynomial (Fin 4) ℂ)) (lin c) = lin c := by
  unfold lin
  simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mul_add, Finset.sum_add_distrib]
  have hz : ∑ i, (C (c i) * C (q i) : MvPolynomial (Fin 4) ℂ) = 0 := by
    have e : ∑ i, (C (c i) * C (q i) : MvPolynomial (Fin 4) ℂ) = C (∑ i, q i * c i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [← C_mul, mul_comm])
    rw [e, h, map_zero]
  rw [hz, add_zero]

theorem key (p : Fin 3 → (Fin 4 → ℂ)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin 4) ℂ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      (∀ i, OMA.S_mo_140983.HasMult P (p i) m) ∧ d ^ 3 + m ^ 2 < ∑ _i : Fin 3, m ^ 3 := by
  obtain ⟨c, hc0, hc⟩ := exists_orth p
  refine ⟨m, lin c ^ m, pow_ne_zero m (lin_ne_zero c hc0), ?_, ?_, ?_⟩
  · have h := (lin_hom c).pow m
    rwa [one_mul] at h
  · intro j s hs
    rw [map_pow, shift c (p j) (hc j)]
    exact ((lin_hom c).pow m).coeff_eq_zero (by rw [one_mul]; exact ne_of_lt hs)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by norm_num)
    have h2 : 0 < m ^ 3 := pow_pos hm 3
    linarith

end OMA.MO140983

theorem OMA.solution : type_of% @OMA.S_mo_140983.main := by
  intro p _ m hm
  exact OMA.MO140983.key p m hm
