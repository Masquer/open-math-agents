import OMAStatements.S_mo_325896
import Mathlib

namespace OMA.MO325896

open OMA.S_mo_325896
open MvPolynomial

variable (k : Type) [Field k] (p : ℕ)

theorem part1 [Fact p.Prime] [CharP k p] : f1 k p ^ p + f2 k p = 0 := by
  have hg : g k p = X 0 ^ p + X 1 := rfl
  unfold f1 f2
  rw [sub_pow_char, ← pow_mul, ← sq]
  linear_combination (-1 : MvPolynomial (Fin 2) k) * hg

noncomputable def F : Polynomial (Polynomial k) →ₐ[k] MvPolynomial (Fin 2) k :=
  Polynomial.aevalTower (Polynomial.aeval (f1 k p)) (g k p)

noncomputable def G : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X + Polynomial.X ^ p,
    Polynomial.X - (Polynomial.C Polynomial.X + Polynomial.X ^ p) ^ p]

theorem F_C (q : Polynomial k) : F k p (Polynomial.C q) = Polynomial.aeval (f1 k p) q := by
  unfold F
  rw [Polynomial.aevalTower_C]

theorem F_CX : F k p (Polynomial.C Polynomial.X) = f1 k p := by
  rw [F_C, Polynomial.aeval_X]

theorem F_X : F k p Polynomial.X = g k p := by
  unfold F
  rw [Polynomial.aevalTower_X]

theorem G_X0 : G k p (X 0) = Polynomial.C Polynomial.X + Polynomial.X ^ p := by
  unfold G
  simp

theorem G_X1 :
    G k p (X 1) = Polynomial.X - (Polynomial.C Polynomial.X + Polynomial.X ^ p) ^ p := by
  unfold G
  simp

theorem G_g : G k p (g k p) = Polynomial.X := by
  unfold g
  rw [map_add, map_pow, G_X0, G_X1]
  ring

theorem G_f1 : G k p (f1 k p) = Polynomial.C Polynomial.X := by
  unfold f1
  rw [map_sub, map_pow, G_g, G_X0]
  ring

theorem FG : (F k p).comp (G k p) = AlgHom.id k (MvPolynomial (Fin 2) k) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · show F k p (G k p (X 0)) = X 0
    rw [G_X0, map_add, map_pow, F_CX, F_X]
    unfold f1
    ring
  · show F k p (G k p (X 1)) = X 1
    rw [G_X1, map_sub, map_pow, map_add, map_pow, F_CX, F_X]
    have h0 : f1 k p + g k p ^ p = X 0 := by
      unfold f1
      ring
    rw [h0]
    unfold g
    ring

theorem GF : (G k p).comp (F k p) = AlgHom.id k (Polynomial (Polynomial k)) := by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext
    show G k p (F k p (Polynomial.C Polynomial.X)) = Polynomial.C Polynomial.X
    rw [F_CX, G_f1]
  · show G k p (F k p Polynomial.X) = Polynomial.X
    rw [F_X, G_g]

noncomputable def e : Polynomial (Polynomial k) ≃ₐ[k] MvPolynomial (Fin 2) k :=
  AlgEquiv.ofAlgHom (F k p) (G k p) (FG k p) (GF k p)

noncomputable def τ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X, -Polynomial.X ^ p]

theorem τ_X0 : τ k p (X 0) = Polynomial.X := by
  unfold τ
  simp

theorem τ_X1 : τ k p (X 1) = -Polynomial.X ^ p := by
  unfold τ
  simp

theorem psi_eq [Fact p.Prime] [CharP k p] :
    (MvPolynomial.aeval ![f1 k p, f2 k p] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) =
      (Polynomial.aeval (f1 k p)).comp (τ k p) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · show MvPolynomial.aeval ![f1 k p, f2 k p] (X 0) = Polynomial.aeval (f1 k p) (τ k p (X 0))
    rw [τ_X0, Polynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  · show MvPolynomial.aeval ![f1 k p, f2 k p] (X 1) = Polynomial.aeval (f1 k p) (τ k p (X 1))
    rw [τ_X1, map_neg, map_pow, Polynomial.aeval_X, MvPolynomial.aeval_X]
    show f2 k p = -f1 k p ^ p
    linear_combination part1 k p

theorem iota_inj : Function.Injective
    (Polynomial.aeval (f1 k p) : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k) := by
  intro a b hab
  have h1 : ∀ q : Polynomial k, Polynomial.aeval (f1 k p) q = e k p (Polynomial.C q) := by
    intro q
    show _ = F k p (Polynomial.C q)
    rw [F_C]
  rw [h1, h1] at hab
  exact Polynomial.C_injective ((e k p).injective hab)

theorem ker_tau :
    RingHom.ker (τ k p) = Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hπ : (Ideal.Quotient.mkₐ k (Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)})).comp
        ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).comp (τ k p)) =
        Ideal.Quotient.mkₐ k (Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)}) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · show Ideal.Quotient.mk _ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) (τ k p (X 0))) =
          Ideal.Quotient.mk _ (X 0)
        rw [τ_X0, Polynomial.aeval_X]
      · show Ideal.Quotient.mk _ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) (τ k p (X 1))) =
          Ideal.Quotient.mk _ (X 1)
        rw [τ_X1, map_neg, map_pow, Polynomial.aeval_X, Ideal.Quotient.eq]
        have hneg : (-(X 0 : MvPolynomial (Fin 2) k) ^ p - X 1) = -(X 0 ^ p + X 1) := by ring
        rw [hneg]
        exact neg_mem (Ideal.subset_span rfl)
    have h2 := AlgHom.congr_fun hπ x
    change Ideal.Quotient.mk _ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) (τ k p x)) =
      Ideal.Quotient.mk _ x at h2
    rw [hx, map_zero, map_zero] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2.symm
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, SetLike.mem_coe, RingHom.mem_ker, map_add, map_pow, τ_X0, τ_X1]
    ring

theorem ker_psi [Fact p.Prime] [CharP k p] :
    RingHom.ker (MvPolynomial.aeval ![f1 k p, f2 k p] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) =
      Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)} := by
  rw [← ker_tau k p]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, psi_eq k p]
  show Polynomial.aeval (f1 k p) (τ k p x) = 0 ↔ τ k p x = 0
  constructor
  · intro h
    exact iota_inj k p (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]

theorem tau_surj : Function.Surjective (τ k p) := by
  intro q
  refine ⟨Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) q, ?_⟩
  have h : (τ k p).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)) =
      AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    show τ k p (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X, τ_X0]
  exact AlgHom.congr_fun h q

theorem part4 : Nonempty ((MvPolynomial (Fin 2) k ⧸
    Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)}) ≃ₐ[k] Polynomial k) :=
  ⟨(Ideal.quotientEquivAlgOfEq k (ker_tau k p).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (tau_surj k p))⟩

theorem main' : ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
    f1 k p ^ p + f2 k p = 0 ∧
    (∃ e : Polynomial (Polynomial k) ≃ₐ[k] MvPolynomial (Fin 2) k,
      e (Polynomial.C Polynomial.X) = f1 k p ∧ e Polynomial.X = g k p) ∧
    RingHom.ker (MvPolynomial.aeval ![f1 k p, f2 k p] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) =
      Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)} ∧
    Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)})
      ≃ₐ[k] Polynomial k) := by
  intro k _ p _ _
  exact ⟨part1 k p, ⟨e k p, F_CX k p, F_X k p⟩, ker_psi k p, part4 k p⟩

end OMA.MO325896

theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  exact OMA.MO325896.main'
