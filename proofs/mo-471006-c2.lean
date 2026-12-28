import OMAStatements.S_mo_471006_c2
import Mathlib

namespace OMA.MO471006C2

open OMA.S_mo_471006_c2

open OMA.S_mo_471006_c2

open Polynomial

noncomputable def qq : ℕ → ℤ[X]
  | 0 => X - C 2
  | (m+1) => (qq m).comp ((X - C 2) ^ 2)

theorem qq_monic (m : ℕ) : (qq m).Monic := by
  induction m with
  | zero => exact monic_X_sub_C 2
  | succ m ih =>
    show ((qq m).comp ((X - C 2) ^ 2)).Monic
    refine ih.comp ((monic_X_sub_C 2).pow 2) ?_
    rw [natDegree_pow, natDegree_X_sub_C]
    norm_num

theorem qq_deg (m : ℕ) : (qq m).natDegree = 2 ^ m := by
  induction m with
  | zero => exact natDegree_X_sub_C 2
  | succ m ih =>
    show ((qq m).comp ((X - C 2) ^ 2)).natDegree = 2 ^ (m + 1)
    rw [natDegree_comp, ih, natDegree_pow, natDegree_X_sub_C, pow_succ]

theorem two_zero : (Int.castRingHom (ZMod 2)) (2 : ℤ) = 0 := by decide

theorem qq_mod2 (m : ℕ) : (qq m).map (Int.castRingHom (ZMod 2)) = X ^ (2 ^ m) := by
  induction m with
  | zero =>
    show (X - C (2 : ℤ)).map (Int.castRingHom (ZMod 2)) = X ^ (2 ^ 0)
    rw [Polynomial.map_sub, map_X, map_C, two_zero, C_0, sub_zero, pow_zero, pow_one]
  | succ m ih =>
    show ((qq m).comp ((X - C 2) ^ 2)).map (Int.castRingHom (ZMod 2)) = X ^ (2 ^ (m + 1))
    rw [map_comp, ih, X_pow_comp, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      two_zero, C_0, sub_zero, ← pow_mul]
    congr 1
    ring

theorem qq_coeff_even (m n : ℕ) (hn : n < 2 ^ m) : (2 : ℤ) ∣ (qq m).coeff n := by
  have h := congrArg (fun p => p.coeff n) (qq_mod2 m)
  simp only [coeff_map, coeff_X_pow] at h
  rw [if_neg (Nat.ne_of_lt hn), eq_intCast] at h
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h

theorem qq_eval4 (m : ℕ) : (qq m).eval 4 = 2 := by
  induction m with
  | zero =>
    show (X - C (2 : ℤ)).eval 4 = 2
    norm_num
  | succ m ih =>
    show ((qq m).comp ((X - C 2) ^ 2)).eval 4 = 2
    have h4 : ((X - C (2 : ℤ)) ^ 2).eval 4 = 4 := by norm_num
    rw [eval_comp, h4, ih]

theorem qq_coeff0 (m : ℕ) : (qq m).coeff 0 = -2 ∨ (qq m).coeff 0 = 2 := by
  cases m with
  | zero =>
    left
    show (X - C (2 : ℤ)).coeff 0 = -2
    simp
  | succ m =>
    right
    show ((qq m).comp ((X - C 2) ^ 2)).coeff 0 = 2
    have h4 : ((X - C (2 : ℤ)) ^ 2).eval 0 = 4 := by norm_num
    rw [coeff_zero_eq_eval_zero, eval_comp, h4, qq_eval4]

theorem qq_irred (m : ℕ) : Irreducible (qq m) := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  apply irreducible_of_eisenstein_criterion hP
  · rw [(qq_monic m).leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [coe_lt_degree, qq_deg] at hn
    rw [Ideal.mem_span_singleton]
    exact qq_coeff_even m n hn
  · apply natDegree_pos_iff_degree_pos.mp
    rw [qq_deg]
    positivity
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rcases qq_coeff0 m with h | h <;> rw [h] <;> norm_num
  · exact (qq_monic m).isPrimitive

theorem step_lemma (R : Multiset ℝ) (hR : ∀ s ∈ R, 0 < s ∧ s < 4) :
    ∃ R' : Multiset ℝ,
      ((R.map (fun r => X - C r)).prod).comp ((X - C (2 : ℝ)) ^ 2) =
        (R'.map (fun r => X - C r)).prod ∧
      (∀ s ∈ R', 0 < s ∧ s < 4) ∧ R'.sum = 4 * (R.card : ℝ) ∧
      (R'.card : ℝ) = 2 * (R.card : ℝ) := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | cons a R ih =>
    obtain ⟨R', h1, h2, h3, h4⟩ := ih (fun s hs => hR s (Multiset.mem_cons_of_mem hs))
    have ha := hR a (Multiset.mem_cons_self a R)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt a := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.2 ha.1
    have hat : a = t ^ 2 := by rw [ht]; exact (Real.sq_sqrt ha.1.le).symm
    have ht2 : t < 2 := by nlinarith [ha.2]
    refine ⟨(2 + t) ::ₘ (2 - t) ::ₘ R', ?_, ?_, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, mul_comp, h1, Multiset.map_cons,
        Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc]
      congr 1
      rw [sub_comp, X_comp, C_comp, hat]
      simp only [map_add, map_sub, map_pow]
      ring
    · intro s hs
      rw [Multiset.mem_cons, Multiset.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · constructor <;> linarith
      · constructor <;> linarith
      · exact h2 s hs
    · rw [Multiset.sum_cons, Multiset.sum_cons, h3, Multiset.card_cons]
      push_cast
      ring
    · rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]
      push_cast
      linarith

theorem two_real : (Int.castRingHom ℝ) (2 : ℤ) = 2 := by norm_num

theorem qq_real (m : ℕ) : ∃ R : Multiset ℝ,
    (qq m).map (Int.castRingHom ℝ) = (R.map (fun r => X - C r)).prod ∧
    (∀ s ∈ R, 0 < s ∧ s < 4) ∧ R.sum = 2 * (R.card : ℝ) := by
  induction m with
  | zero =>
    refine ⟨{2}, ?_, ?_, ?_⟩
    · show (X - C (2 : ℤ)).map (Int.castRingHom ℝ) = _
      rw [Polynomial.map_sub, map_X, map_C, two_real, Multiset.map_singleton,
        Multiset.prod_singleton]
    · intro s hs
      rw [Multiset.mem_singleton] at hs
      subst hs
      constructor <;> norm_num
    · simp
  | succ m ih =>
    obtain ⟨R, h1, h2, _⟩ := ih
    obtain ⟨R', k1, k2, k3, k4⟩ := step_lemma R h2
    refine ⟨R', ?_, k2, ?_⟩
    · show ((qq m).comp ((X - C 2) ^ 2)).map (Int.castRingHom ℝ) = _
      rw [map_comp, h1, ← k1, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, two_real]
    · rw [k3, k4]
      ring

theorem qq_mem (m : ℕ) : qq m ∈ P 4 2 := by
  obtain ⟨R, h1, h2, h3⟩ := qq_real m
  have hroots : ((qq m).map (Int.castRingHom ℝ)).roots = R := by
    rw [h1]
    exact roots_multiset_prod_X_sub_C R
  have hsplit : ((qq m).map (Int.castRingHom ℝ)).Splits := by
    rw [h1]
    refine Splits.multisetProd (fun f hf => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hf
    exact Splits.X_sub_C r
  have hcard := splits_iff_card_roots.1 hsplit
  rw [hroots, (qq_monic m).natDegree_map, qq_deg] at hcard
  have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨qq_monic m, qq_irred m, hsplit, ?_, ?_⟩
  · rw [hroots]
    exact h2
  · rw [hroots, h3, qq_deg, hcard, mul_div_assoc, div_self hne, mul_one]

theorem main' : ¬ (
    ∀ K t : ℝ, 0 < K → 0 < t → (P K t).Finite
   ) := by
  intro h
  have hinj : Function.Injective qq := by
    intro a b hab
    have h2 := congrArg natDegree hab
    rw [qq_deg, qq_deg] at h2
    exact Nat.pow_right_injective (le_refl 2) h2
  exact (Set.infinite_of_injective_forall_mem hinj qq_mem) (h 4 2 (by norm_num) (by norm_num))

end OMA.MO471006C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471006_c2.main) := by
  exact OMA.MO471006C2.main'
