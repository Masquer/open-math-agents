import OMAStatements.S_arxiv_2107_06248_c2
import Mathlib

namespace P210706248
open OMA.S_arxiv_2107_06248_c2 Filter

lemma logb {m : ℕ} (hm : 3 ≤ m) : 0 < Real.log (Real.log (m : ℝ)) := by
  apply Real.log_pos
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith [Real.exp_one_lt_d9]

lemma bad (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Finite (G n)]
    (h : ∀ᶠ n in atTop, (Nat.card (G n)).Prime) : ¬ BestPossible G := by
  rintro ⟨c, hc, hG⟩
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 h
  obtain ⟨n, H, h1, h2, h3⟩ := hG ((∑ i ∈ Finset.range n₀, Nat.card (G i)) + 1)
  have hdvd := H.index_dvd_card
  have hle := Nat.le_of_dvd Nat.card_pos hdvd
  by_cases hn : n < n₀
  · have := Finset.single_le_sum (f := fun i => Nat.card (G i)) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.2 hn)
    omega
  · have hp := h₀ n (not_lt.1 hn)
    have hi : H.index = Nat.card (G n) := by
      rcases (Nat.dvd_prime hp).1 hdvd with h | h
      · omega
      · exact h
    have hcard : Nat.card H = 1 := by
      have := H.card_mul_index
      rw [hi] at this
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [this, one_mul])
    have hab : Nat.card (Abelianization H) ≤ 1 := by
      rw [← hcard]
      exact Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective (s := commutator H))
    have : (1 : ℝ) < (H.index : ℝ) ^ (c / Real.log (Real.log (H.index : ℝ))) :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < H.index)) (div_pos hc (logb h2))
    have h4 : (Nat.card (Abelianization H) : ℝ) ≤ 1 := by exact_mod_cast hab
    linarith

lemma good (G : ℕ → Type) [∀ n, CommGroup (G n)] [∀ n, Finite (G n)]
    (hpp : ∀ n, IsPrimePow (Nat.card (G n)))
    (ht : Tendsto (fun n => Nat.card (G n)) atTop atTop)
    (h : ∃ᶠ n in atTop, ¬ (Nat.card (G n)).Prime) : BestPossible G := by
  refine ⟨1, one_pos, fun N => ?_⟩
  obtain ⟨n, hn, hN⟩ := (h.and_eventually (ht.eventually_ge_atTop ((N + 27) ^ 3))).exists
  obtain ⟨p, k, hp, hk, hpk⟩ := hpp n
  have hp' := hp.nat_prime
  have hk2 : 2 ≤ k := by
    by_contra hlt
    obtain rfl : k = 1 := by omega
    rw [pow_one] at hpk
    exact hn (hpk ▸ hp')
  haveI := Fact.mk hp'
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G n) p (n := k - k / 2)
    (by rw [← hpk]; exact pow_dvd_pow _ (by omega))
  have hidx : H.index = p ^ (k / 2) := by
    have := H.card_mul_index
    rw [hH, ← hpk] at this
    have e : p ^ k = p ^ (k - k / 2) * p ^ (k / 2) := by rw [← pow_add]; congr 1; omega
    rw [e] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp'.pos _) this
  have hbig : N + 27 ≤ H.index := by
    have h1 : (N + 27) ^ 3 ≤ H.index ^ 3 := by
      refine hN.trans ?_
      rw [hidx, ← hpk, ← pow_mul]
      exact Nat.pow_le_pow_right hp'.pos (by omega)
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  refine ⟨n, H, by omega, by omega, ?_⟩
  have hc : Nat.card (Abelianization H) = Nat.card H :=
    Nat.card_congr (Abelianization.equivOfComm (H := H)).symm.toEquiv
  have hle : H.index ≤ Nat.card (Abelianization H) := by
    rw [hc, hH, hidx]; exact Nat.pow_le_pow_right hp'.pos (by omega)
  have hle' : (H.index : ℝ) ≤ Nat.card (Abelianization H) := by exact_mod_cast hle
  refine le_trans ?_ hle'
  have h27 : (27 : ℝ) ≤ H.index := by exact_mod_cast (by omega : 27 ≤ H.index)
  have hl : 1 ≤ Real.log (Real.log (H.index : ℝ)) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h4 : (3 : ℝ) ≤ Real.log (H.index : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h3 3
        _ ≤ _ := by linarith
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  calc (H.index : ℝ) ^ (1 / Real.log (Real.log (H.index : ℝ))) ≤ (H.index : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_one (by linarith)).2 hl)
    _ = _ := Real.rpow_one _

end P210706248

open P210706248 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_06248_c2.main := by
  refine ⟨fun h => ?_, fun G _ _ hpp ht => ⟨fun hb => ?_, good G hpp ht⟩⟩
  · haveI : ∀ n, NeZero (Nat.nth Nat.Prime n) :=
      fun n => ⟨(Nat.prime_nth_prime n).ne_zero⟩
    have hc : ∀ n, Nat.card (Multiplicative (ZMod (Nat.nth Nat.Prime n))) = Nat.nth Nat.Prime n :=
      fun n => by simp
    refine bad (fun n => Multiplicative (ZMod (Nat.nth Nat.Prime n))) ?_ (h _ ?_)
    · exact Eventually.of_forall fun n => by rw [hc]; exact Nat.prime_nth_prime n
    · simp_rw [hc]
      exact (Nat.nth_strictMono Nat.infinite_setOf_prime).tendsto_atTop
  · by_contra hf
    rw [not_frequently] at hf
    exact bad G (hf.mono fun n hn => not_not.1 hn) hb
