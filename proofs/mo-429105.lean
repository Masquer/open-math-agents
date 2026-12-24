import OMAStatements.S_mo_429105
import Mathlib

namespace OMA.MO429105

open OMA.S_mo_429105

open OMA.S_mo_429105

open EllipticOrders

theorem eq_card_le_two {F : Type} [Field F] [Fintype F] (W : WeierstrassCurve.Affine F) (x : F)
    [DecidablePred fun y => W.Equation x y] :
    (Finset.univ.filter fun y => W.Equation x y).card ≤ 2 := by
  by_cases h : ∃ y0, W.Equation x y0
  · obtain ⟨y0, h0⟩ := h
    classical
    have hsub : (Finset.univ.filter fun y => W.Equation x y) ⊆ {y0, -y0 - W.a₁ * x - W.a₃} := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hy' := hy.2
      rw [WeierstrassCurve.Affine.equation_iff] at hy' h0
      rw [Finset.mem_insert, Finset.mem_singleton]
      have hm : (y - y0) * (y + y0 + W.a₁ * x + W.a₃) = 0 := by linear_combination hy' - h0
      rcases mul_eq_zero.mp hm with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · have he : (Finset.univ.filter fun y => W.Equation x y) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y _ hy
      exact h ⟨y, hy⟩
    rw [he]
    simp

theorem orderAt_bounds (E : WeierstrassCurve ℤ) (p : ℕ) (hp : p.Prime) :
    0 < orderAt E p ∧ orderAt E p ≤ 2 * p + 1 := by
  unfold orderAt
  rw [dif_pos hp]
  have : Fact p.Prime := ⟨hp⟩
  classical
  refine ⟨Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right _ _), ?_⟩
  rw [add_comm]
  refine Nat.succ_le_succ (le_trans (Finset.sum_le_card_nsmul _ _ 2 (fun x _ => eq_card_le_two _ x)) ?_)
  rw [Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]

theorem main' : 
    ∀ E : WeierstrassCurve ℤ, E.Δ ≠ 0 → MultiplicityConjecture E →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ B b a : ℕ, 0 < B → 0 < b →
    (((good E B).filter fun p => orderAt E p ≡ a [MOD b]).card : ℝ) ≤
      C * (1 + (B : ℝ) / b) * (B : ℝ) ^ ε
    := by
  intro E _hΔ hM ε hε
  obtain ⟨K, hK, hKb⟩ := hM ε hε
  refine ⟨3 * K * 3 ^ ε, by positivity, ?_⟩
  intro B b a hB hb
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsub : ((good E B).filter fun p => orderAt E p ≡ a [MOD b]) ⊆
      ((Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b])).biUnion
        (fun n => (good E B).filter fun p => orderAt E p = n) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpg := hp.1
    unfold good at hpg
    rw [Finset.mem_filter, Finset.mem_range] at hpg
    have hb2 := orderAt_bounds E p hpg.2.1
    rw [Finset.mem_biUnion]
    refine ⟨orderAt E p, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.2⟩
    · rw [Finset.mem_filter]
      exact ⟨hp.1, rfl⟩
  have hcard : (((good E B).filter fun p => orderAt E p ≡ a [MOD b]).card : ℝ) ≤
      ∑ n ∈ (Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b]),
        (((good E B).filter fun p => orderAt E p = n).card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast h1
  have hterm : ∀ n ∈ (Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b]),
      (((good E B).filter fun p => orderAt E p = n).card : ℝ) ≤ K * (3 ^ ε * (B : ℝ) ^ ε) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have he : ((good E B).filter fun p => orderAt E p = n) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro p hp hpn
        unfold good at hp
        rw [Finset.mem_filter] at hp
        have h3 := (orderAt_bounds E p hp.2.1).1
        omega
      rw [he]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have h1 := hKb n hpos B
      have h2 : (n : ℝ) ^ ε ≤ 3 ^ ε * (B : ℝ) ^ ε := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        apply Real.rpow_le_rpow (by positivity) _ hε.le
        have h4 : (n : ℝ) ≤ 2 * B + 1 := by exact_mod_cast (by omega : n ≤ 2 * B + 1)
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hK.le)
  have hNcard : ((((Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b])).card : ℕ) : ℝ) ≤
      3 * (1 + (B : ℝ) / b) := by
    have h5 : ((Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b])).card ≤ (2 * B + 2) / b + 1 := by
      rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hb]
      split_ifs <;> omega
    have h6 : (((2 * B + 2) / b : ℕ) : ℝ) ≤ ((2 * B + 2 : ℕ) : ℝ) / b := Nat.cast_div_le
    have h7 : ((2 * B + 2 : ℕ) : ℝ) / b = 2 * ((B : ℝ) / b) + 2 / b := by
      push_cast
      ring
    have h8 : (2 : ℝ) / b ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h9 : (0 : ℝ) ≤ (B : ℝ) / b := by positivity
    have h10 : ((((Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b])).card : ℕ) : ℝ) ≤
        (((2 * B + 2) / b : ℕ) : ℝ) + 1 := by exact_mod_cast h5
    linarith
  have hpos : (0 : ℝ) ≤ K * (3 ^ ε * (B : ℝ) ^ ε) := by positivity
  calc (((good E B).filter fun p => orderAt E p ≡ a [MOD b]).card : ℝ)
      ≤ ∑ n ∈ (Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b]),
        (((good E B).filter fun p => orderAt E p = n).card : ℝ) := hcard
    _ ≤ ∑ _n ∈ (Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b]),
        K * (3 ^ ε * (B : ℝ) ^ ε) := Finset.sum_le_sum hterm
    _ = (((Finset.range (2 * B + 2)).filter (fun n => n ≡ a [MOD b])).card : ℝ) *
        (K * (3 ^ ε * (B : ℝ) ^ ε)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (1 + (B : ℝ) / b) * (K * (3 ^ ε * (B : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_right hNcard hpos
    _ = 3 * K * 3 ^ ε * (1 + (B : ℝ) / b) * (B : ℝ) ^ ε := by ring

end OMA.MO429105

theorem OMA.solution : type_of% @OMA.S_mo_429105.main := by
  exact OMA.MO429105.main'
