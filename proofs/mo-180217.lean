import OMAStatements.S_mo_180217
import Mathlib

namespace OMA.MO180217

open OMA.S_mo_180217

open OMA.S_mo_180217

theorem evalSum {R : Type} [CommRing R] (n : ℕ) (c0 : R) (c p : Fin n → R) :
    affineLinearEval n c0 c p = c0 + ∑ i : Fin n, c i * p i := by
  have key : ∀ (l : List (Fin n)) (a : R),
      l.foldl (fun acc i => acc + c i * p i) a = a + (l.map (fun i => c i * p i)).sum := by
    intro l
    induction l with
    | nil =>
      intro a
      simp
    | cons x xs ih =>
      intro a
      rw [List.foldl_cons, ih]
      simp [add_assoc]
  unfold affineLinearEval
  rw [key, Fin.sum_univ_def]

theorem fallingZero (d : ℕ) (x : ℤ) : fallingPoly d x = 0 ↔ ∃ k : ℕ, k < d ∧ x = (k : ℤ) := by
  induction d with
  | zero =>
    show (1 : ℤ) = 0 ↔ _
    constructor
    · intro h
      exact absurd h one_ne_zero
    · intro h
      obtain ⟨k, hk, -⟩ := h
      exact absurd hk (Nat.not_lt_zero k)
  | succ d ih =>
    show fallingPoly d x * (x - (d : ℤ)) = 0 ↔ _
    rw [mul_eq_zero, ih, sub_eq_zero]
    constructor
    · intro h
      rcases h with ⟨k, hk, hk2⟩ | h
      · exact ⟨k, by omega, hk2⟩
      · exact ⟨d, by omega, h⟩
    · intro h
      obtain ⟨k, hk, hk2⟩ := h
      by_cases h1 : k < d
      · exact Or.inl ⟨k, h1, hk2⟩
      · right
        have h2 : k = d := by omega
        rw [hk2, h2]

theorem main' : 
    (∀ (R : Type) [CommRing R] (d : Nat),
      (∀ t : R, fallingCurve d (fallingEmbed d t)) ∧
      (∀ t : R, (fallingEmbed d t).1 = t) ∧
      (∀ p : R × R, fallingCurve d p → fallingEmbed d p.1 = p)) ∧
    (∀ (d : Nat) (p : Int × Int),
      (fallingCurve d p ∧ p.2 = 0) ↔
      ∃ k : Nat, k < d ∧ p = ((k : Int), 0)) ∧
    (∀ (n : Nat), 1 ≤ n →
      IsAffineNonDegenerate n (fun p : Fin n → Int => ∃ t : Int, ratNormalEmbed n t = p) ∧
      (∃ (c0 : Int) (c : Fin n → Int),
        (c0 ≠ 0 ∨ ∃ i : Fin n, c i ≠ 0) ∧
        ∀ t : Int,
          affineLinearEval n c0 c (ratNormalEmbed n t) = 0 ↔
          ∃ k : Nat, k < n ∧ t = (k : Int))) ∧
    (∀ (p : Int × Int),
      ((planeHyperbola p ∧ p.2 = p.1) ↔ (p = (1, 1) ∨ p = (-1, -1))) ∧
      ((planeHyperbola p ∧ p.2 = 1) ↔ p = (1, 1))) ∧
    (∀ (R : Type) [CommRing R], (1 : R) ≠ 0 →
      ∀ p : R × R, ¬ (planeHyperbola p ∧ p.2 = 0)) ∧
    (∀ (R : Type) [CommRing R] (p : R × R × R),
      twistedCubicEqs p ↔ p = (p.1, p.1 ^ 2, p.1 ^ 3)) ∧
    (∀ (p : Int × Int × Int),
      (twistedCubicEqs p ∧ p.2.2 - 3 * p.2.1 + 2 * p.1 = 0) ↔
      (p = (0, 0, 0) ∨ p = (1, 1, 1) ∨ p = (2, 4, 8))) ∧
    (∀ (R : Type) [CommRing R] (y z : R),
      homogQuadric1 (0, 0, y, z) ∧ homogQuadric2 (0, 0, y, z))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ d
    refine ⟨fun t => rfl, fun t => rfl, fun p hp => ?_⟩
    exact Prod.ext rfl (Eq.symm hp)
  · intro d p
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := h
      have h3 : p.2 = fallingPoly d p.1 := h1
      rw [h2] at h3
      obtain ⟨k, hk, hk2⟩ := (fallingZero d p.1).mp h3.symm
      exact ⟨k, hk, Prod.ext hk2 h2⟩
    · intro h
      obtain ⟨k, hk, hk2⟩ := h
      subst hk2
      refine ⟨?_, rfl⟩
      show (0 : ℤ) = fallingPoly d (k : ℤ)
      exact ((fallingZero d k).mpr ⟨k, hk, rfl⟩).symm
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro c0 c h
      have hP : (Polynomial.C c0 + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ ((i : ℕ) + 1) :
          Polynomial ℤ) = 0 := by
        apply Polynomial.funext
        intro t
        have h1 := h (ratNormalEmbed n t) ⟨t, rfl⟩
        rw [evalSum] at h1
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
        exact h1
      have hc0 : c0 = 0 := by
        have h0 := congrArg (fun q => Polynomial.coeff q 0) hP
        simpa [Polynomial.coeff_C_mul_X_pow] using h0
      refine ⟨hc0, fun j => ?_⟩
      have hj := congrArg (fun q => Polynomial.coeff q ((j : ℕ) + 1)) hP
      simpa [Polynomial.coeff_C_mul_X_pow, hc0, Fin.val_inj] using hj
    · let Q : Polynomial ℤ := ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (k : ℤ))
      have hmon : Q.Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)
      have hdeg : Q.natDegree = n := by
        show (∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (k : ℤ))).natDegree = n
        rw [Polynomial.natDegree_prod_of_monic]
        · simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        · intro k _
          exact Polynomial.monic_X_sub_C _
      refine ⟨Q.coeff 0, fun i => Q.coeff ((i : ℕ) + 1), Or.inr ⟨⟨n - 1, by omega⟩, ?_⟩,
        fun t => ?_⟩
      · show Q.coeff (n - 1 + 1) ≠ 0
        rw [show n - 1 + 1 = n by omega]
        have h1 := hmon.coeff_natDegree
        rw [hdeg] at h1
        rw [h1]
        exact one_ne_zero
      · rw [evalSum]
        show Q.coeff 0 + ∑ i : Fin n, Q.coeff ((i : ℕ) + 1) * t ^ ((i : ℕ) + 1) = 0 ↔ _
        have he : Q.eval t =
            Q.coeff 0 + ∑ i : Fin n, Q.coeff ((i : ℕ) + 1) * t ^ ((i : ℕ) + 1) := by
          rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ',
            Fin.sum_univ_eq_sum_range (fun i => Q.coeff (i + 1) * t ^ (i + 1)) n,
            pow_zero, mul_one, add_comm]
        rw [← he]
        show Polynomial.eval t (∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (k : ℤ))) = 0 ↔ _
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
        constructor
        · intro h
          obtain ⟨k, hk, hk2⟩ := h
          have h2 : t - (k : ℤ) = 0 := by simpa using hk2
          exact ⟨k, Finset.mem_range.mp hk, sub_eq_zero.mp h2⟩
        · intro h
          obtain ⟨k, hk, hk2⟩ := h
          exact ⟨k, Finset.mem_range.mpr hk, by simp [hk2]⟩
  · intro p
    obtain ⟨x, y⟩ := p
    refine ⟨?_, ?_⟩
    · show (x * y = 1 ∧ y = x) ↔ ((x, y) = (1, 1) ∨ (x, y) = (-1, -1))
      simp only [Prod.mk.injEq]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := h
        subst h2
        have h3 : (y - 1) * (y + 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h3 with h4 | h4
        · left
          constructor <;> linarith
        · right
          constructor <;> linarith
      · intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1
          subst h2
          simp
        · subst h1
          subst h2
          simp
    · show (x * y = 1 ∧ y = 1) ↔ (x, y) = (1, 1)
      simp only [Prod.mk.injEq]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := h
        subst h2
        exact ⟨by linarith, rfl⟩
      · intro h
        obtain ⟨h1, h2⟩ := h
        subst h1
        subst h2
        simp
  · intro R _ h1 p hp
    obtain ⟨h2, h3⟩ := hp
    have h4 : p.1 * p.2 = 1 := h2
    rw [h3, mul_zero] at h4
    exact h1 h4.symm
  · intro R _ p
    obtain ⟨x, y, z⟩ := p
    show (y = x ^ 2 ∧ z = x * y) ↔ (x, y, z) = (x, x ^ 2, x ^ 3)
    simp only [Prod.mk.injEq, true_and]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := h
      subst h1
      subst h2
      exact ⟨rfl, by ring⟩
    · intro h
      obtain ⟨h1, h2⟩ := h
      subst h1
      subst h2
      exact ⟨rfl, by ring⟩
  · intro p
    obtain ⟨x, y, z⟩ := p
    show ((y = x ^ 2 ∧ z = x * y) ∧ z - 3 * y + 2 * x = 0) ↔
      ((x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 1) ∨ (x, y, z) = (2, 4, 8))
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      subst h1
      subst h2
      have h4 : x * ((x - 1) * (x - 2)) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp h4 with h5 | h5
      · left
        subst h5
        simp
      · rcases mul_eq_zero.mp h5 with h6 | h6
        · right
          left
          have hx : x = 1 := by linarith
          subst hx
          simp
        · right
          right
          have hx : x = 2 := by linarith
          subst hx
          simp
    · intro h
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · subst h1
        subst h2
        subst h3
        simp
      · subst h1
        subst h2
        subst h3
        simp
      · subst h1
        subst h2
        subst h3
        simp
  · intro R _ y z
    refine ⟨?_, ?_⟩
    · show y * (0 : R) = (0 : R) ^ 2
      simp
    · show z * (0 : R) = (0 : R) * y
      simp

end OMA.MO180217

theorem OMA.solution : type_of% @OMA.S_mo_180217.main := by
  exact OMA.MO180217.main'
