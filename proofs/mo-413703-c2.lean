import OMAStatements.S_mo_413703_c2

open Finset MvPolynomial OMA.S_mo_413703_c2

namespace HeronDifferences

variable {n : ℕ}

private theorem row_count (a : Fin n) : (rows a).card = 2 ^ (n - 1) := by
  have hr := Fintype.card_filter_piFinset_const_eq_of_mem
    (univ : Finset Bool) a (mem_univ true)
  rw [Fintype.piFinset_univ] at hr
  simpa [rows] using hr

private theorem degree_bound (a : Fin n) : (Q a).totalDegree ≤ 2 ^ (n - 1) := by
  unfold Q
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _s ∈ rows a, 1 := by
      apply sum_le_sum
      intro s _
      apply totalDegree_finsetSum_le
      intro i _
      split <;> simp
    _ = _ := by simp [row_count]

private def moment (r d : ℕ) : ℤ :=
  ∑ j ∈ range (2 * r + 1), weight r j * ((j : ℤ) - r) ^ d

private theorem moment_diff (r d : ℕ) :
    moment r d = (fwdDiff (1 : ℤ))^[2 * r] (fun x : ℤ => x ^ d) (-(r : ℤ)) := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [moment, weight, sub_eq_add_neg, add_comm]

private theorem moment_top (r : ℕ) : moment r (2 * r) = (2 * r).factorial := by
  rw [moment_diff, fwdDiff_iter_eq_factorial]
  simp

private theorem moment_low {r d : ℕ} (h : d < 2 * r) : moment r d = 0 := by
  rw [moment_diff, fwdDiff_iter_pow_eq_zero_of_lt h]
  rfl

private theorem separate (p : Fin n → ℕ) (d : Fin n →₀ ℕ) (c : ℤ) :
    (∑ k ∈ grid p, (∏ i, weight (p i) (k i)) *
      (c * ∏ i, ((k i : ℤ) - p i) ^ d i)) = c * ∏ i, moment (p i) (d i) := by
  unfold moment grid
  rw [prod_univ_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [prod_mul_distrib, mul_left_comm]

private theorem expand_grid (a : Fin n) (p : Fin n → ℕ) :
    numerator a p =
      ∑ d ∈ (Q a).support, (Q a).coeff d * ∏ i, moment (p i) (d i) := by
  have heval (k : Fin n → ℕ) :
      (∏ s ∈ rows a, ∑ i, if s i then (k i : ℤ) - p i else -((k i : ℤ) - p i)) =
      eval (fun i => (k i : ℤ) - p i) (Q a) := by
    simp [Q, apply_ite (eval (fun i => (k i : ℤ) - p i))]
  unfold numerator
  simp_rw [heval, eval_eq', mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => separate p d _

private theorem deficit (hn : 3 ≤ n) (a : Fin n) (p : Fin n → ℕ)
    (hp : (∑ i, p i) = 2 ^ (n - 2))
    (d : Fin n →₀ ℕ) (hd : d ∈ (Q a).support) (hne : d ≠ twice p) :
    ∃ i, d i < 2 * p i := by
  have hdeg := (le_totalDegree hd).trans (degree_bound a)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
  have hsum : (∑ i, 2 * p i) = 2 ^ (n - 1) := by
    rw [← mul_sum, hp, show n - 1 = n - 2 + 1 by omega, pow_succ, mul_comm]
  by_contra! h
  have heq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h i)).mp
    (le_antisymm (sum_le_sum (fun i _ => h i)) (hdeg.trans_eq hsum.symm))
  exact hne (Finsupp.ext fun i => (heq i (mem_univ i)).symm)

private theorem extraction (hn : 3 ≤ n) (a : Fin n) (p : Fin n → ℕ)
    (hp : (∑ i, p i) = 2 ^ (n - 2)) :
    numerator a p = (Q a).coeff (twice p) * denominator p := by
  rw [expand_grid, sum_eq_single (twice p)]
  · congr 1
    exact prod_congr rfl fun i _ => moment_top (p i)
  · intro d hd hne
    obtain ⟨i, hi⟩ := deficit hn a p hp d hd hne
    rw [prod_eq_zero (mem_univ i) (moment_low hi), mul_zero]
  · intro h
    simp only [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, zero_mul]

private theorem count_opposite {a b : Fin n} (hab : a ≠ b) :
    ((rows a).filter fun s => s b = false).card = 2 ^ (n - 2) := by
  let sets := Function.update (fun _ : Fin n => (univ : Finset Bool)) a {true}
  have hrows : rows a = Fintype.piFinset sets := by
    unfold sets
    rw [Fintype.piFinset_update_singleton_eq_filter_piFinset_eq
        (fun _ : Fin n => (univ : Finset Bool)) a (mem_univ true),
      Fintype.piFinset_univ]
    rfl
  have hb : false ∈ sets b := by simp [sets, hab.symm]
  rw [hrows, Fintype.card_filter_piFinset_eq_of_mem sets b hb]
  have ha : a ∈ (univ : Finset (Fin n)).erase b := by simp [hab]
  rw [← mul_prod_erase _ _ ha]
  have hc : ((univ.erase b).erase a).card = n - 2 := by
    rw [card_erase_of_mem ha, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
    omega
  have hprod : (∏ i ∈ (univ.erase b).erase a, (sets i).card) =
      ∏ _i ∈ (univ.erase b).erase a, 2 := by
    apply prod_congr rfl
    intro i hi
    simp [sets, (mem_erase.mp hi).1]
  rw [hprod, prod_const, hc]
  simp [sets]

private def linear (x : Fin n → ℤ) (s : Fin n → Bool) : ℤ :=
  ∑ i, if s i then x i else -x i

private def flipRow (s : Fin n → Bool) : Fin n → Bool := fun i => !(s i)

private theorem flip_linear (x : Fin n → ℤ) (s : Fin n → Bool) :
    linear x (flipRow s) = -linear x s := by
  unfold linear
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases h : s i <;> simp [flipRow, h]

private theorem anchor (hn : 3 ≤ n) (x : Fin n → ℤ) (a b : Fin n) :
    (∏ s ∈ rows a, linear x s) = ∏ s ∈ rows b, linear x s := by
  by_cases hab : a = b
  · rw [hab]
  have heven : Even ((rows a).filter fun s => s b = false).card := by
    rw [count_opposite hab]
    exact Nat.even_pow.mpr ⟨by decide, by omega⟩
  have hflip : (∏ s ∈ rows a with s b = false, -linear x s) =
      ∏ s ∈ rows b with s a = false, linear x s := by
    apply prod_nbij' flipRow flipRow
    · simp [rows, flipRow]
      exact fun _ h₁ h₂ => ⟨h₂, h₁⟩
    · simp [rows, flipRow]
      exact fun _ h₁ h₂ => ⟨h₂, h₁⟩
    · intro s _
      funext i
      simp [flipRow]
    · intro s _
      funext i
      simp [flipRow]
    · exact fun s _ => (flip_linear x s).symm
  rw [prod_neg, heven.neg_one_pow, one_mul] at hflip
  rw [← prod_filter_mul_prod_filter_not (rows a) (fun s => s b = false),
    ← prod_filter_mul_prod_filter_not (rows b) (fun s => s a = false), hflip]
  have hsame : ((rows a).filter fun s => ¬s b = false) =
      (rows b).filter fun s => ¬s a = false := by
    ext s
    simp [rows, and_comm]
  rw [hsame]

private theorem reindex_rows (σ : Equiv.Perm (Fin n)) (b : Fin n) (x : Fin n → ℤ) :
    (∏ s ∈ rows b, linear (x ∘ σ) s) = ∏ s ∈ rows (σ b), linear x s := by
  apply prod_equiv (Equiv.arrowCongr σ (Equiv.refl Bool))
  · intro s
    simp [rows, Equiv.arrowCongr]
  · intro s _
    apply Fintype.sum_equiv σ
    intro i
    simp [Equiv.arrowCongr]

private theorem symmetric (hn : 3 ≤ n) (a b : Fin n) (σ : Equiv.Perm (Fin n))
    (p : Fin n → ℕ) : formula b (p ∘ σ) = formula a p := by
  have hden : denominator (p ∘ σ) = denominator p := by
    exact Fintype.prod_equiv σ _ _ fun _ => rfl
  unfold formula
  rw [hden]
  congr 1
  unfold numerator
  symm
  apply sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ℕ))
  · intro k
    simp only [grid, Fintype.mem_piFinset, Equiv.arrowCongr, Equiv.coe_fn_mk,
      Equiv.symm_symm, Equiv.refl_apply, Function.comp_apply]
    exact σ.surjective.forall (p := fun i => k i ∈ range (2 * p i + 1))
  · intro k _
    let x : Fin n → ℤ := fun i => (k i : ℤ) - p i
    congr 1
    · symm
      exact Fintype.prod_equiv σ _ _ fun _ => rfl
    · exact (anchor hn x a (σ b)).trans (reindex_rows σ b x).symm

end HeronDifferences

open HeronDifferences

theorem OMA.solution : type_of% @OMA.S_mo_413703_c2.main := by
  intro n hn a p hp
  have he := extraction hn a p hp
  refine ⟨he, ?_, fun b σ => symmetric hn a b σ p⟩
  have hd : denominator p ≠ 0 := by
    unfold denominator
    exact prod_ne_zero_iff.mpr fun i _ => by
      exact_mod_cast Nat.factorial_ne_zero (2 * p i)
  rw [formula, he, Int.mul_ediv_cancel _ hd]
