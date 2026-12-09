import OMAStatements.S_mo_356682
import Mathlib

open OMA.S_mo_356682 in
theorem OMA.solution : type_of% @OMA.S_mo_356682.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T ε L hT hε
    obtain ⟨K, hK1, hKL⟩ : ∃ K : ℝ, 1 < K ∧ L < K :=
      ⟨max L 1 + 1, by have := le_max_right L 1; linarith, by have := le_max_left L 1; linarith⟩
    have hE : 0 < Real.exp (K * T) := Real.exp_pos _
    obtain ⟨w, hw0, hw1, hwE⟩ : ∃ w : ℝ, 0 < w ∧ w < 1 ∧ w * Real.exp (K * T) ≤ ε := by
      refine ⟨min (1 / 2) (ε / Real.exp (K * T)), lt_min (by norm_num) (div_pos hε hE), ?_, ?_⟩
      · have := min_le_left (1 / 2 : ℝ) (ε / Real.exp (K * T))
        linarith
      · have h1 := min_le_right (1 / 2 : ℝ) (ε / Real.exp (K * T))
        calc min (1 / 2) (ε / Real.exp (K * T)) * Real.exp (K * T)
            ≤ ε / Real.exp (K * T) * Real.exp (K * T) := mul_le_mul_of_nonneg_right h1 hE.le
          _ = ε := by field_simp
    refine ⟨K, w, hK1, hKL, hw0, hw1, ?_, ?_⟩
    · simp [mixture]
    · intro t ht
      have h1 : Real.exp t ≤ Real.exp (K * t) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_pos.mpr hK1).le ht.1]
      have h2 : Real.exp (K * t) ≤ Real.exp (K * T) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left ht.2 (by linarith : (0 : ℝ) ≤ K)]
      have h3 : mixture 1 K w t - Real.exp t = w * (Real.exp (K * t) - Real.exp t) := by
        simp only [mixture, one_mul]
        ring
      rw [h3, abs_le]
      have h4 := mul_nonneg hw0.le (sub_nonneg.mpr h1)
      have h5 := mul_le_mul_of_nonneg_left h2 hw0.le
      have h6 := mul_nonneg hw0.le (Real.exp_pos t).le
      constructor <;> nlinarith
  · intro T r K a b lo hi hrK hT
    have hd : ∀ s ∈ T, 0 < Real.exp (K * s) - Real.exp (r * s) := by
      intro s hs
      have h1 : r * s < K * s := mul_lt_mul_of_pos_right hrK (hT s hs)
      linarith [Real.exp_lt_exp.mpr h1]
    have hlo : ∀ s ∈ T, ∀ w y : ℝ, (fraction r K s y ≤ w ↔ y ≤ mixture r K w s) := by
      intro s hs w y
      unfold fraction mixture
      rw [div_le_iff₀ (hd s hs)]
      constructor <;> intro h <;> nlinarith
    have hhi : ∀ s ∈ T, ∀ w y : ℝ, (w ≤ fraction r K s y ↔ mixture r K w s ≤ y) := by
      intro s hs w y
      unfold fraction mixture
      rw [le_div_iff₀ (hd s hs)]
      constructor <;> intro h <;> nlinarith
    have hne : (insert a (T.image (fun s => fraction r K s (lo s)))).Nonempty := Finset.insert_nonempty _ _
    have hM : leastFraction T r K a lo = (insert a (T.image (fun s => fraction r K s (lo s)))).max' hne := rfl
    have hMa : a ≤ leastFraction T r K a lo := by
      rw [hM]
      exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hMs : ∀ s ∈ T, fraction r K s (lo s) ≤ leastFraction T r K a lo := by
      intro s hs
      rw [hM]
      exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun s => fraction r K s (lo s)) hs))
    have hMle : ∀ w : ℝ, a ≤ w → (∀ s ∈ T, fraction r K s (lo s) ≤ w) → leastFraction T r K a lo ≤ w := by
      intro w haw hw
      rw [hM]
      apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
        exact haw
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
        exact hw s hs
    constructor
    · rintro ⟨w, ⟨haw, hwb⟩, hobs⟩
      have hMw : leastFraction T r K a lo ≤ w :=
        hMle w haw (fun s hs => (hlo s hs w (lo s)).mpr (hobs s hs).1)
      exact ⟨le_trans hMw hwb, fun s hs => le_trans hMw ((hhi s hs w (hi s)).mpr (hobs s hs).2)⟩
    · rintro ⟨hMb, hMhi⟩
      refine ⟨leastFraction T r K a lo, ⟨hMa, hMb⟩, ?_⟩
      intro s hs
      exact ⟨(hlo s hs _ (lo s)).mp (hMs s hs), (hhi s hs _ (hi s)).mp (hMhi s hs)⟩
  · intro n T δ Q lo hi hδ
    constructor
    · rintro ⟨k, a, ⟨hkinj, hpos⟩, hL, hobs⟩
      refine ⟨fun i => Real.exp (δ * k i), a, ?_, ?_, hL, ?_⟩
      · intro i j hij
        have h1 : δ * k i = δ * k j := Real.exp_injective hij
        exact hkinj (mul_left_cancel₀ hδ.ne' h1)
      · intro i
        refine ⟨(hpos i).1, ?_⟩
        have h1 : 0 < δ * k i := mul_pos hδ (hpos i).2
        calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ < Real.exp (δ * k i) := Real.exp_lt_exp.mpr h1
      · intro j hj
        have e : ∀ i, a i * Real.exp ((j : ℝ) * δ * k i) = a i * Real.exp (δ * k i) ^ j := by
          intro i
          rw [mul_assoc, Real.exp_nat_mul]
        have h := hobs j hj
        simp only [e] at h
        exact h
    · rintro ⟨q, a, hqinj, hpos, hL, hobs⟩
      have hq0 : ∀ i, 0 < q i := fun i => lt_trans one_pos (hpos i).2
      have hδ' : δ ≠ 0 := hδ.ne'
      have hexp : ∀ i, Real.exp (δ * (Real.log (q i) / δ)) = q i := by
        intro i
        have h1 : δ * (Real.log (q i) / δ) = Real.log (q i) := by field_simp
        rw [h1, Real.exp_log (hq0 i)]
      refine ⟨fun i => Real.log (q i) / δ, a, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i j hij
        have h2 : Real.log (q i) / δ = Real.log (q j) / δ := hij
        have h1 : Real.log (q i) = Real.log (q j) := by
          first
            | exact (div_left_inj' hδ').mp h2
            | exact div_left_injective₀ hδ' h2
        have h3 : q i = q j := by
          calc q i = Real.exp (Real.log (q i)) := (Real.exp_log (hq0 i)).symm
            _ = Real.exp (Real.log (q j)) := by rw [h1]
            _ = q j := Real.exp_log (hq0 j)
        exact hqinj h3
      · intro i
        exact ⟨(hpos i).1, div_pos (Real.log_pos (hpos i).2) hδ⟩
      · show hasLargest (fun i => Real.exp (δ * (Real.log (q i) / δ))) Q
        rw [funext hexp]
        exact hL
      · intro j hj
        have e : ∀ i, a i * Real.exp ((j : ℝ) * δ * (Real.log (q i) / δ)) = a i * q i ^ j := by
          intro i
          rw [mul_assoc, Real.exp_nat_mul, hexp i]
        show lo j ≤ ∑ i, a i * Real.exp ((j : ℝ) * δ * (Real.log (q i) / δ)) ∧
          ∑ i, a i * Real.exp ((j : ℝ) * δ * (Real.log (q i) / δ)) ≤ hi j
        simp only [e]
        exact hobs j hj
