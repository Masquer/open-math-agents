import OMAStatements.S_mo_441379_c2
import Mathlib

namespace Pf441379
open OMA.S_mo_441379_c2

private lemma forced_mono {r N M : ℕ} (h : Forced r N) (hNM : N ≤ M) : Forced r M := by
  intro C
  obtain ⟨x, y, d, hx, hy, hd, h1, h2, h3⟩ := h C
  exact ⟨x, y, d, hx, hy, hd, h1.trans hNM, h2.trans hNM, h3⟩

/-- Squares are forced for some `N`, by the Hales-Jewett theorem on words over `{0,1}²`. -/
private lemma exists_forced (r : ℕ) : ∃ N, Forced r N := by
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 2 × Fin 2) (Fin r)
  refine ⟨1 + Fintype.card ι, fun C => ?_⟩
  obtain ⟨l, c, hc⟩ := hι fun v => C (1 + ∑ i, (v i).1.val) (1 + ∑ i, (v i).2.val)
  classical
  let s : Finset ι := Finset.univ.filter fun i => l.idxFun i = none
  have hs : 0 < s.card := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.2 ⟨i, by simp [s, hi]⟩
  have h1 : ∀ p : Fin 2 × Fin 2, ∑ i, (l p i).1.val = ∑ i, (l (0, 0) i).1.val + s.card * p.1.val := by
    intro p
    have : s.card * p.1.val = ∑ i, if l.idxFun i = none then p.1.val else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, h]
  have h2 : ∀ p : Fin 2 × Fin 2, ∑ i, (l p i).2.val = ∑ i, (l (0, 0) i).2.val + s.card * p.2.val := by
    intro p
    have : s.card * p.2.val = ∑ i, if l.idxFun i = none then p.2.val else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, h]
  have b1 : ∑ i, (l (1, 1) i).1.val ≤ Fintype.card ι := by
    calc _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => by omega
      _ = _ := by simp
  have b2 : ∑ i, (l (1, 1) i).2.val ≤ Fintype.card ι := by
    calc _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => by omega
      _ = _ := by simp
  have e1 := h1 (1, 1)
  have e2 := h2 (1, 1)
  have c00 := hc (0, 0)
  have c10 := hc (1, 0)
  have c01 := hc (0, 1)
  have c11 := hc (1, 1)
  simp only [] at c00 c10 c01 c11
  rw [h1, h2] at c10 c01 c11
  simp only [Fin.val_zero, Fin.val_one, mul_one, mul_zero, add_zero] at e1 e2 c10 c01 c11
  refine ⟨1 + ∑ i, (l (0, 0) i).1.val, 1 + ∑ i, (l (0, 0) i).2.val, s.card, by omega, by omega, hs,
    by omega, by omega, ?_, ?_, ?_⟩
  · rw [c00, add_assoc, c10]
  · rw [c00, add_assoc, c01]
  · rw [c00, add_assoc, add_assoc, c11]

private lemma forced_iff (r N : ℕ) : Forced r N ↔ f r ≤ N :=
  ⟨fun h => Nat.sInf_le h, fun h => forced_mono (Nat.sInf_mem (exists_forced r)) h⟩

/-- A 2-colouring of `(ℤ/13)²`, one binary number per row. -/
private def T (a b : ℕ) : Bool :=
  ([2665, 6467, 5080, 2702, 443, 5346, 4663, 1925, 5420, 7321, 2548, 1119, 3890].getD a 0).testBit b

/-- `T` has no monochromatic square modulo 13. -/
private lemma T_free : ∀ a < 13, ∀ b < 13, ∀ e < 13, e ≠ 0 →
    ¬ (T a b = T ((a + e) % 13) b ∧ T a b = T a ((b + e) % 13) ∧
      T a b = T ((a + e) % 13) ((b + e) % 13)) := by
  have h : ∀ a b e : Fin 13, (e.val == 0 || !(T a b == T ((a.val + e) % 13) b &&
      (T a b == T a ((b.val + e) % 13) && T a b == T ((a.val + e) % 13) ((b.val + e) % 13)))) = true := by
    decide +kernel
  intro a ha b hb e he h0 h1
  have := h ⟨a, ha⟩ ⟨b, hb⟩ ⟨e, he⟩
  simp [h0, ← h1.1, ← h1.2.1, ← h1.2.2] at this

/-- A 2-colouring of the 14 by 14 grid, one binary number per row. -/
private def G (a b : ℕ) : Bool :=
  ([5659, 7088, 12501, 5510, 1772, 11317, 13665, 8619, 15117, 3544, 6254, 11971, 854, 5658].getD
    a 0).testBit b

/-- `G` has no monochromatic square inside the grid. -/
private lemma G_free : ∀ a < 14, ∀ b < 14, ∀ e < 14, e ≠ 0 → a + e < 14 → b + e < 14 →
    ¬ (G a b = G (a + e) b ∧ G a b = G a (b + e) ∧ G a b = G (a + e) (b + e)) := by
  have h : ∀ a b e : Fin 14, (e.val == 0 || (decide (14 ≤ a.val + e) || (decide (14 ≤ b.val + e) ||
      !(G a b == G (a.val + e) b &&
        (G a b == G a (b.val + e) && G a b == G (a.val + e) (b.val + e)))))) = true := by
    decide +kernel
  intro a ha b hb e he h0 h2 h3 h1
  have := h ⟨a, ha⟩ ⟨b, hb⟩ ⟨e, he⟩
  simp [h0, ← h1.1, ← h1.2.1, ← h1.2.2] at this
  omega

/-- Colour by `T` on each of the `k` base-13 digits: no monochromatic square in `{1,…,13^k}²`. -/
private lemma not_forced_pow {r k : ℕ} (hk : 2 ^ k ≤ r) : ¬ Forced r (13 ^ k) := by
  intro h
  have hc : Fintype.card (Fin k → Bool) ≤ Fintype.card (Fin r) := by simpa using hk
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨x, y, d, hx, hy, hd, h1, h2, e1, e2, e3⟩ :=
    h fun x y => g fun i => T (x / 13 ^ i.val % 13) (y / 13 ^ i.val % 13)
  obtain ⟨i, e, he, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 13 (by norm_num)
  have hik : i < k := by
    have : 13 ^ i < 13 ^ k := by
      have : 13 ^ i ≤ 13 ^ i * e := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hd)
      omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have q : ∀ z, (z + 13 ^ i * e) / 13 ^ i % 13 = (z / 13 ^ i % 13 + e % 13) % 13 := by
    intro z
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod]
  have e1' := congrFun (g.injective e1) ⟨i, hik⟩
  have e2' := congrFun (g.injective e2) ⟨i, hik⟩
  have e3' := congrFun (g.injective e3) ⟨i, hik⟩
  simp only [q] at e1' e2' e3'
  exact T_free _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) (e % 13)
    (Nat.mod_lt _ (by norm_num)) (fun h0 => he (Nat.dvd_of_mod_eq_zero h0)) ⟨e1', e2', e3'⟩

private lemma not_forced_two : ¬ Forced 2 14 := by
  intro h
  obtain ⟨x, y, d, hx, hy, hd, h1, h2, e1, e2, e3⟩ :=
    h fun x y => finTwoEquiv.symm (G (x - 1) (y - 1))
  have e1' := finTwoEquiv.symm.injective e1
  have e2' := finTwoEquiv.symm.injective e2
  have e3' := finTwoEquiv.symm.injective e3
  rw [Nat.sub_add_comm hx] at e1' e3'
  rw [Nat.sub_add_comm hy] at e2' e3'
  exact G_free _ (by omega) _ (by omega) d (by omega) hd.ne' (by omega) (by omega) ⟨e1', e2', e3'⟩

end Pf441379

open OMA.S_mo_441379_c2 Pf441379 in
theorem OMA.solution : type_of% @OMA.S_mo_441379_c2.main := by
  refine ⟨fun r hr => ⟨forced_iff r, ?_⟩, le_antisymm ?_ ?_, ?_⟩
  · have := not_forced_pow (Nat.pow_log_le_self 2 (by omega : r ≠ 0))
    rw [forced_iff] at this
    exact not_le.1 this
  · rw [← forced_iff]
    exact fun C => ⟨1, 1, 1, le_rfl, le_rfl, one_pos, le_rfl, le_rfl,
      Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · by_contra h
    obtain ⟨x, y, d, hx, hy, hd, h1, _⟩ := (forced_iff 1 1).2 (by omega) fun _ _ => 0
    omega
  · have := not_forced_two
    rw [forced_iff] at this
    omega
