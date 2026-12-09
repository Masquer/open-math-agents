import OMAStatements.S_mo_307338
import Mathlib

open OMA.S_mo_307338 in
theorem OMA.solution : type_of% @OMA.S_mo_307338.main := by
  intro n a ha r hr0 hr1 hprod
  have hapos : ∀ i, 0 < a i := fun i => (ha i).1
  have hlast : 1 ≤ 1 / a (Fin.last (n + 2)) := by
    rw [le_div_iff₀ (hapos _)]
    linarith [(ha (Fin.last (n + 2))).2]
  have hD : (∏ _j : Fin (n + 3), r) = r ^ (n + 3) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hE : ∀ (f : Fin (n + 3) → ℝ) (i : Fin (n + 3)), f i ≠ 0 →
      ∏ j ∈ Finset.univ.erase i, f j = (∏ j, f j) / f i := by
    intro f i hfi
    rw [eq_div_iff hfi, mul_comm]
    exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)
  have hA : areaSq a = ∑ i, (r ^ (n + 3) / a i) ^ 2 := by
    simp only [areaSq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hE a i (hapos i).ne', hprod]
  have hC : areaSq (fun _ : Fin (n + 3) => r) = ∑ _i : Fin (n + 3), (r ^ (n + 3) / r) ^ 2 := by
    simp only [areaSq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hE (fun _ : Fin (n + 3) => r) i hr0.ne', hD]
  obtain ⟨z, hz⟩ : ∃ z : Fin (n + 3) → ℝ, ∀ i, z i = (r / a i) ^ 2 := ⟨_, fun _ => rfl⟩
  have hzpos : ∀ i, 0 < z i := fun i => by
    rw [hz]
    exact pow_pos (div_pos hr0 (hapos i)) 2
  have hK : 0 < (r ^ (n + 3) / r) ^ 2 := pow_pos (div_pos (pow_pos hr0 _) hr0) 2
  have hterm : ∀ i, (r ^ (n + 3) / a i) ^ 2 = (r ^ (n + 3) / r) ^ 2 * z i := by
    intro i
    rw [hz, ← mul_pow, div_mul_div_comm, mul_comm (r ^ (n + 3)) r, mul_div_mul_left _ _ hr0.ne']
  have hA' : areaSq a = (r ^ (n + 3) / r) ^ 2 * ∑ i, z i := by
    rw [hA, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hC' : areaSq (fun _ : Fin (n + 3) => r)
      = (r ^ (n + 3) / r) ^ 2 * ∑ _i : Fin (n + 3), (1 : ℝ) := by
    rw [hC, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (mul_one _).symm)
  have hprodz : ∏ i, z i = 1 := by
    have h : ∏ i, z i = ((∏ _i : Fin (n + 3), r) / ∏ i, a i) ^ 2 := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun i _ => hz i)
    rw [h, hD, hprod, div_self (pow_pos hr0 _).ne', one_pow]
  have hlogsum : ∑ i, Real.log (z i) = 0 := by
    rw [← Real.log_prod (fun i _ => (hzpos i).ne'), hprodz, Real.log_one]
  have hnn : ∀ i, 0 ≤ z i - 1 - Real.log (z i) := fun i => by
    have h := Real.log_le_sub_one_of_pos (hzpos i)
    linarith
  have hsum : ∑ i, (z i - 1) = ∑ i, (z i - 1 - Real.log (z i)) := by
    rw [Finset.sum_sub_distrib (f := fun i => z i - 1) (g := fun i => Real.log (z i)), hlogsum, sub_zero]
  have hdiff : areaSq a - areaSq (fun _ : Fin (n + 3) => r)
      = (r ^ (n + 3) / r) ^ 2 * ∑ i, (z i - 1 - Real.log (z i)) := by
    rw [hA', hC', ← hsum, Finset.sum_sub_distrib (f := fun i => z i) (g := fun _ => (1 : ℝ)), mul_sub]
  have hS0 : 0 ≤ ∑ i, (z i - 1 - Real.log (z i)) := Finset.sum_nonneg (fun i _ => hnn i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold clipped
    constructor
    · rintro ⟨hb, -, -, h⟩
      rw [zero_div, zero_add] at h
      exact ⟨hb, h⟩
    · rintro ⟨hb, h⟩
      refine ⟨hb, le_refl 0, zero_le_one, ?_⟩
      rw [zero_div, zero_add]
      exact h
  · intro x
    unfold clipped
    constructor
    · exact fun h => h.1
    · intro hb
      have hb' : (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 ≤ 3 / 2 := hb
      refine ⟨hb, zero_le_one, le_refl 1, ?_⟩
      have h2 : 0 ≤ ∑ i, x i / a i.castSucc :=
        Finset.sum_nonneg (fun i _ => div_nonneg (hb'.1 i).1 (hapos _).le)
      linarith
  · unfold clipped
    rintro ⟨-, -, -, h⟩
    simp only [Pi.zero_apply, zero_div, Finset.sum_const_zero, add_zero] at h
    linarith
  · unfold clipped base
    refine ⟨⟨fun i => ?_, ?_⟩, zero_le_one, le_refl 1, ?_⟩
    · simp only [Pi.zero_apply]
      norm_num
    · simp only [Pi.zero_apply]
      norm_num
    · simp only [Pi.zero_apply, zero_div, Finset.sum_const_zero, add_zero]
      exact hlast
  · linarith [hdiff, mul_nonneg hK.le hS0]
  · constructor
    · intro hEq
      have h0 : (r ^ (n + 3) / r) ^ 2 * ∑ i, (z i - 1 - Real.log (z i)) = 0 := by
        rw [← hdiff, hEq, sub_self]
      have h1 : ∑ i, (z i - 1 - Real.log (z i)) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hK.ne'
        · exact h
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h1
      intro i
      have h3 : z i - 1 - Real.log (z i) = 0 := h2 i (Finset.mem_univ i)
      have h4 : z i = 1 := by
        by_contra hne
        have h := Real.log_lt_sub_one_of_pos (hzpos i) hne
        linarith
      rw [hz] at h4
      have h5 : r / a i = 1 :=
        (pow_eq_one_iff_of_nonneg (div_pos hr0 (hapos i)).le two_ne_zero).mp h4
      exact ((div_eq_one_iff_eq (hapos i).ne').mp h5).symm
    · intro hall
      have hfun : a = fun _ => r := funext hall
      rw [hfun]
