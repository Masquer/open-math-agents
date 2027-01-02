import OMAStatements.S_arxiv_2311_13071_c2

open OMA.S_arxiv_2311_13071_c2 Filter MeasureTheory
open scoped Topology

private theorem admissible_l1 (d : ℕ) : Admissible (l1 d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro n x
    constructor
    · intro hx
      funext w
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => abs_nonneg (x i))).mp hx w (Finset.mem_univ w))
    · rintro rfl
      simp [l1]
  · intro n x y
    unfold l1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => abs_add_le (x w) (y w)
  · intro n a x
    simp [l1, Pi.smul_apply, abs_mul, Finset.mul_sum]
  · intro m n x y
    apply le_of_eq
    unfold l1
    rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type
      (fun p : Word d m × Word d n => |x p.1| * |y p.2|)]
    exact Fintype.sum_equiv (splitWord d m n) _ _ fun w => abs_mul _ _
  · intro n σ x
    exact Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl (Fin d))) _ _ fun _ => rfl
  · intro i
    unfold l1
    rw [Finset.sum_eq_single (fun _ : Fin 1 => i)]
    · simp
    · intro w _ h
      have hne : w 0 ≠ i := fun he => h (funext fun j => by
        rw [Subsingleton.elim j 0]
        exact he)
      simp [hne]
    · simp

/-- 每个单纯形积分项恰好含有 n 个增量因子。 -/
private theorem scale_level {d : ℕ} (V : Mat d) (ω : Sample d) (s t : ℝ)
    (n m : ℕ) :
    level ((2 : ℝ) • V) ω s t n m = (2 : ℝ)^n • level V ω s t n m := by
  funext w
  simp only [level, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum, mul_div_assoc]

private theorem scale_term {d : ℕ} {N : Norms d} (hN : Admissible N)
    {S T : (n : ℕ) → Tensor d n} (h : ∀ n, T n = (2 : ℝ)^n • S n)
    {n : ℕ} (hn : 0 < n) : term N T n = 4 * term N S n := by
  have hpow : ((2 : ℝ)^n) ^ ((2 : ℝ) / n) = 4 := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]
    norm_num
  have hg : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  unfold term
  rw [h n, hN.2.2.2.1, abs_of_pos (by positivity : 0 < (2 : ℝ)^n),
    mul_left_comm, Real.mul_rpow (by positivity) (mul_nonneg hg.le (hN.1 _ _)), hpow]

/-- 仅用两矩阵的尾量等式就能推出 κ = 0，无需关于布朗运动常数的估计。 -/
private theorem forced_zero {N : Norms 3} (hN : Admissible N) {κ : ℝ}
    (hI : TailLaw N κ 1) (hD : TailLaw N κ ((2 : ℝ) • 1)) : κ = 0 := by
  have hd : Matrix.det ((2 : ℝ) • (1 : Mat 3)) = 8 := by
    norm_num [Matrix.det_smul]
  have : IsProbabilityMeasure (law 3) := by unfold law; infer_instance
  obtain ⟨ω, hi, hdil⟩ := (Filter.Eventually.and hI hD).exists
  obtain ⟨S, hS, a⟩ := hi 0 1 le_rfl zero_lt_one
  obtain ⟨T, hT, b⟩ := hdil 0 1 le_rfl zero_lt_one
  have hscale : ∀ n, T n = (2 : ℝ)^n • S n := by
    intro n
    apply tendsto_nhds_unique (hT n)
    simpa only [funext (scale_level (1 : Mat 3) ω 0 1 n)] using
      (hS n).const_smul ((2 : ℝ)^n)
  apply le_antisymm
  · by_contra! hk
    -- 猜想给出的两个上极限分别为 κ 和 8κ，而逐项缩放因子为 4。
    have upper := a.1 (3 * κ / 2) (by simp; linarith)
    have lower := b.2 (7 * κ) (by rw [hd]; norm_num; linarith)
    obtain ⟨n, hn, hu, hp⟩ :=
      (lower.and_eventually (upper.and (eventually_gt_atTop 0))).exists
    rw [scale_term hN hscale hp] at hn
    linarith
  · by_contra! hk
    obtain ⟨n, hn⟩ := (a.1 0 (by simpa using hk)).exists
    have hg : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact hn.not_ge (Real.rpow_nonneg (mul_nonneg hg.le (hN.1 _ _)) _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_13071_c2.main) := by
  intro conjecture
  have hN := admissible_l1 3
  obtain ⟨κ, hbound, hV⟩ := conjecture 3 (by decide) (l1 3) hN
  have hk := forced_zero hN (hV 1 (by simp))
    (hV ((2 : ℝ) • 1) (by norm_num [Matrix.det_smul]))
  have h := hbound rfl
  norm_num [hk] at h
