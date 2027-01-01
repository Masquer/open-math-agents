import OMAStatements.S_arxiv_2209_04597_c2
import Mathlib

namespace KA2209
open OMA.S_arxiv_2209_04597_c2

lemma int_iff {b m : ℕ} (hb : 2 ≤ b) : (∃ z : ℤ, (m : ℚ) * (1 - 1 / (b : ℚ)) = z) ↔ b ∣ m := by
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz⟩
    have h : (m : ℚ) = ((m : ℤ) - z : ℤ) * b := by
      push_cast; rw [← hz]; field_simp; ring
    have h2 : (m : ℤ) = ((m : ℤ) - z) * b := by exact_mod_cast h
    exact Int.natCast_dvd_natCast.mp ⟨(m : ℤ) - z, by rw [mul_comm]; exact h2⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(b : ℤ) * k - k, ?_⟩
    push_cast; field_simp

lemma isIndex_iff {r : ℕ} {b : Fin r → ℕ} (hb : ∀ i, 2 ≤ b i) (m : ℕ) :
    IsIndex b m ↔ (0 < m ∧ ∀ i, b i ∣ m) ∧ ∀ k, 0 < k → (∀ i, b i ∣ k) → m ≤ k := by
  unfold IsIndex IsLeast lowerBounds
  simp only [int_iff (hb _), Set.mem_ofPred_eq, and_imp]

lemma index_eq {r : ℕ} {b : Fin r → ℕ} (hb : ∀ i, 2 ≤ b i) {m L : ℕ} (h : IsIndex b m) (hL : 0 < L)
    (h1 : ∀ i, b i ∣ L) (h2 : ∀ k, (∀ i, b i ∣ k) → L ∣ k) : m = L := by
  obtain ⟨⟨a, c⟩, d⟩ := (isIndex_iff hb m).mp h
  exact le_antisymm (d L hL h1) (Nat.le_of_dvd a (h2 m c))

/-- sort and clear denominators -/
lemma sorted {n r : ℕ} {b : Fin r → ℕ} (h : IsCYPair n r b) :
    ∃ c : Fin r → ℕ, Monotone c ∧ IsCYPair n r c ∧ ∀ m, IsIndex b m → IsIndex c m := by
  refine ⟨b ∘ Tuple.sort b, Tuple.monotone_sort b, ⟨fun i => h.1 _, ?_⟩, fun m hm => ?_⟩
  · rw [← h.2]
    exact Equiv.sum_comp (Tuple.sort b) (fun i => 1 - 1 / (b i : ℚ))
  · rw [isIndex_iff h.1] at hm
    refine (isIndex_iff (b := b ∘ Tuple.sort b) (fun i => h.1 _) m).mpr ?_
    refine ⟨⟨hm.1.1, fun i => hm.1.2 _⟩, fun k hk h' => hm.2 k hk fun i => ?_⟩
    have := h' ((Tuple.sort b).symm i)
    simpa using this

lemma r_bounds {n r : ℕ} {b : Fin r → ℕ} (h : IsCYPair n r b) : n + 1 < r ∧ r ≤ 2 * (n + 1) := by
  have h1 : ∀ i, (1 : ℚ) / 2 ≤ 1 - 1 / (b i : ℚ) := by
    intro i
    have : (2 : ℚ) ≤ b i := by exact_mod_cast h.1 i
    have : 1 / (b i : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have h2 : ∀ i, 1 - 1 / (b i : ℚ) < 1 := by
    intro i
    have : (2 : ℚ) ≤ b i := by exact_mod_cast h.1 i
    have : 0 < 1 / (b i : ℚ) := by positivity
    linarith
  have a1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
  rw [h.2] at a1
  simp at a1
  have hr : r ≠ 0 := by
    rintro rfl
    have := h.2
    simp at this
    have h3 : (0 : ℚ) ≤ n := by positivity
    linarith
  have a2 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin r)))
    ⟨⟨0, Nat.pos_of_ne_zero hr⟩, Finset.mem_univ _⟩ (fun i _ => h2 i)
  rw [h.2] at a2
  simp at a2
  constructor
  · exact_mod_cast a2
  · have : (r : ℚ) ≤ 2 * (n + 1) := by linarith
    exact_mod_cast this

/-- three unit fractions with sum one -/
lemma three {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : b * c + a * c + a * b = a * b * c) :
    (a = 3 ∧ b = 3 ∧ c = 3) ∨ (a = 2 ∧ b = 4 ∧ c = 4) ∨ (a = 2 ∧ b = 3 ∧ c = 6) := by
  have h3 : a ≤ 3 := by
    by_contra hh
    push Not at hh
    have e1 : a * b ≤ b * c := by nlinarith
    have e2 : a * c ≤ b * c := by nlinarith
    have e3 : 4 * (b * c) ≤ a * (b * c) := Nat.mul_le_mul_right _ hh
    have hb0 : 0 < b := by omega
    have hc0 : 0 < c := by omega
    have : 0 < b * c := by positivity
    nlinarith
  have hc : 0 < c := by omega
  interval_cases a
  · have hb4 : b ≤ 4 := by
      by_contra hh
      push Not at hh
      nlinarith
    interval_cases b <;> omega
  · have hb4 : b ≤ 3 := by
      by_contra hh
      push Not at hh
      nlinarith
    interval_cases b
    omega

/-- four unit fractions with sum one -/
lemma four {a b c d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d) :
    ∃ L, 0 < L ∧ L ≤ 42 ∧ a ∣ L ∧ b ∣ L ∧ c ∣ L ∧ d ∣ L := by
  have hd : 0 < d := by omega
  have hc : 0 < c := by omega
  have hb : 0 < b := by omega
  have ha4 : a ≤ 4 := by
    by_contra hh
    push Not at hh
    have e0 : 0 < b * c * d := by positivity
    have e1 : a * c * d ≤ b * c * d := by gcongr
    have e2 : a * b * d ≤ b * c * d := by
      calc a * b * d ≤ c * b * d := by gcongr; omega
        _ = b * c * d := by ring
    have e3 : a * b * c ≤ b * c * d := by
      calc a * b * c ≤ d * b * c := by gcongr; omega
        _ = b * c * d := by ring
    have e4 : 5 * (b * c * d) ≤ a * (b * c * d) := Nat.mul_le_mul_right _ hh
    nlinarith
  have hb6 : b ≤ 6 := by
    by_contra hh
    push Not at hh
    have f0 : 0 < c * d := by positivity
    have f1 : b * d ≤ c * d := by gcongr
    have f2 : b * c ≤ c * d := by rw [mul_comm c d]; gcongr; omega
    have f3 : 7 * (c * d) ≤ b * (c * d) := Nat.mul_le_mul_right _ hh
    interval_cases a <;> nlinarith
  have hc12 : c ≤ 12 := by
    by_contra hh
    push Not at hh
    have f3 : 13 * d ≤ c * d := Nat.mul_le_mul_right _ hh
    interval_cases a <;> interval_cases b <;> first | omega | nlinarith
  have key : ∀ a' b' c' d' : ℕ, a = a' → b = b' → c = c' → d = d' →
      (0 < Nat.lcm (Nat.lcm a' b') (Nat.lcm c' d') ∧ Nat.lcm (Nat.lcm a' b') (Nat.lcm c' d') ≤ 42) →
      ∃ L, 0 < L ∧ L ≤ 42 ∧ a ∣ L ∧ b ∣ L ∧ c ∣ L ∧ d ∣ L := by
    rintro a' b' c' d' rfl rfl rfl rfl hh
    exact ⟨_, hh.1, hh.2, (Nat.dvd_lcm_left a b).trans (Nat.dvd_lcm_left _ _),
      (Nat.dvd_lcm_right a b).trans (Nat.dvd_lcm_left _ _),
      (Nat.dvd_lcm_left c d).trans (Nat.dvd_lcm_right _ _),
      (Nat.dvd_lcm_right c d).trans (Nat.dvd_lcm_right _ _)⟩
  have hd42 : d ≤ 42 := by
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | (exfalso; omega)
    | (have hdd : ∃ d', d = d' := ⟨_, rfl⟩
       interval_cases d <;> first
        | (exfalso; omega)
        | exact key _ _ _ _ rfl rfl rfl rfl (by decide))

lemma one_div_sum3 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : 1 / (a : ℚ) + 1 / b + 1 / c = 1) : b * c + a * c + a * b = a * b * c := by
  have : (a : ℚ) ≠ 0 := by positivity
  have : (b : ℚ) ≠ 0 := by positivity
  have : (c : ℚ) ≠ 0 := by positivity
  field_simp at h
  have h' : ((b * c + a * c + a * b : ℕ) : ℚ) = (a * b * c : ℕ) := by push_cast; linarith
  exact_mod_cast h'

lemma inv_le_half {a : ℕ} (ha : 2 ≤ a) : 1 / (a : ℚ) ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha)

lemma eq_two {a : ℕ} (ha : 2 ≤ a) (h : (1 : ℚ) / 2 ≤ 1 / (a : ℚ)) : a = 2 := by
  have h0 : (0 : ℚ) < a := by positivity
  rw [div_le_div_iff₀ (by norm_num) h0] at h
  have : (a : ℚ) ≤ 2 := by linarith
  have : a ≤ 2 := by exact_mod_cast this
  omega

lemma dim_two_bound {m : ℕ} (hm : m ∈ indices 2) : m ≤ 42 := by
  obtain ⟨r, b, h, hi⟩ := hm
  obtain ⟨c, hmono, hc, hidx⟩ := sorted h
  have hi := hidx m hi
  have hr := r_bounds hc
  have hmin := ((isIndex_iff hc.1 m).mp hi).2
  have hs := hc.2
  have h2 := hc.1
  obtain ⟨hr1, hr2⟩ := hr
  have hr3 : 4 ≤ r := by omega
  have hr4 : r ≤ 6 := by omega
  clear h hidx hi hr1 hr2
  interval_cases r
  · simp only [Fin.sum_univ_four] at hs
    have m1 : c 0 ≤ c 1 := hmono (by decide)
    have m2 : c 1 ≤ c 2 := hmono (by decide)
    have m3 : c 2 ≤ c 3 := hmono (by decide)
    have q0 := h2 0
    have q1 := h2 1
    have q2 := h2 2
    have q3 := h2 3
    have e : c 1 * c 2 * c 3 + c 0 * c 2 * c 3 + c 0 * c 1 * c 3 + c 0 * c 1 * c 2 =
        c 0 * c 1 * c 2 * c 3 := by
      have : (c 0 : ℚ) ≠ 0 := by positivity
      have : (c 1 : ℚ) ≠ 0 := by positivity
      have : (c 2 : ℚ) ≠ 0 := by positivity
      have : (c 3 : ℚ) ≠ 0 := by positivity
      have hs' : 1 / (c 0 : ℚ) + 1 / c 1 + 1 / c 2 + 1 / c 3 = 1 := by push_cast at hs; linarith
      field_simp at hs'
      have h' : ((c 1 * c 2 * c 3 + c 0 * c 2 * c 3 + c 0 * c 1 * c 3 + c 0 * c 1 * c 2 : ℕ) : ℚ)
          = (c 0 * c 1 * c 2 * c 3 : ℕ) := by push_cast; linarith
      exact_mod_cast h'
    obtain ⟨L, l0, l1, d0, d1, d2, d3⟩ := four q0 m1 m2 m3 e
    exact (hmin L l0 (fun i => by fin_cases i <;> assumption)).trans l1
  · simp only [Fin.sum_univ_five] at hs
    have q0 := h2 0
    have q1 := h2 1
    have q2 := h2 2
    have q3 := h2 3
    have q4 := h2 4
    have m1 : c 0 ≤ c 1 := hmono (by decide)
    have m2 : c 1 ≤ c 2 := hmono (by decide)
    have m3 : c 2 ≤ c 3 := hmono (by decide)
    have m4 : c 3 ≤ c 4 := hmono (by decide)
    have inv : ∀ {x y : ℕ}, 2 ≤ x → x ≤ y → 1 / (y : ℚ) ≤ 1 / x := fun hx hxy =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hxy)
    have i1 := inv q0 m1
    have i2 := inv q1 m2
    have i3 := inv q2 m3
    have i4 := inv q3 m4
    have hh := inv_le_half q0
    have c1 : c 1 = 2 := by
      by_contra hne
      have h3 : 3 ≤ c 1 := by omega
      have : 1 / (c 1 : ℚ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h3)
      push_cast at hs
      linarith
    have c0 : c 0 = 2 := by omega
    have e := three q2 m3 m4 (one_div_sum3 q2 q3 q4 (by
      rw [c0, c1] at hs; push_cast at hs; linarith))
    refine (hmin 12 (by norm_num) (fun i => ?_)).trans (by norm_num)
    rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> fin_cases i <;>
      simp [c0, c1, x, y, z] <;> decide
  · have hall : ∀ i, c i = 2 := by
      by_contra hne
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      have hlt : ∑ i : Fin 6, (1 / 2 : ℚ) < ∑ i, (1 - 1 / (c i : ℚ)) := by
        apply Finset.sum_lt_sum
        · intro j _
          have := inv_le_half (h2 j); linarith
        · refine ⟨i, Finset.mem_univ _, ?_⟩
          by_contra h'
          exact hi (eq_two (h2 i) (by linarith))
      rw [hs] at hlt
      norm_num at hlt
    exact (hmin 2 (by norm_num) (fun i => by rw [hall i])).trans (by norm_num)

lemma dim_one {m : ℕ} (hm : m ∈ indices 1) : m ∈ ({2, 3, 4, 6} : Set ℕ) := by
  obtain ⟨r, b, h, hi⟩ := hm
  obtain ⟨c, hmono, hc, hidx⟩ := sorted h
  have hi := hidx m hi
  obtain ⟨hr1, hr2⟩ := r_bounds hc
  have hs := hc.2
  have h2 := hc.1
  have hr3 : 3 ≤ r := by omega
  have hr4 : r ≤ 4 := by omega
  clear h hidx hr1 hr2
  interval_cases r
  · simp only [Fin.sum_univ_three] at hs
    have m1 : c 0 ≤ c 1 := hmono (by decide)
    have m2 : c 1 ≤ c 2 := hmono (by decide)
    have e := three (h2 0) m1 m2 (one_div_sum3 (h2 0) (h2 1) (h2 2) (by push_cast at hs; linarith))
    have hc2 : c 2 = 3 ∨ c 2 = 4 ∨ c 2 = 6 := by omega
    have : m = c 2 := by
      apply index_eq h2 hi (by omega)
      · intro i
        rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> fin_cases i <;>
          simp [x, y, z] <;> decide
      · intro k hk; exact hk 2
    rw [this]
    rcases hc2 with h | h | h <;> simp [h]
  · have hall : ∀ i, c i = 2 := by
      by_contra hne
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      have hlt : ∑ i : Fin 4, (1 / 2 : ℚ) < ∑ i, (1 - 1 / (c i : ℚ)) := by
        apply Finset.sum_lt_sum
        · intro j _
          have := inv_le_half (h2 j); linarith
        · refine ⟨i, Finset.mem_univ _, ?_⟩
          by_contra h'
          exact hi (eq_two (h2 i) (by linarith))
      rw [hs] at hlt
      norm_num at hlt
    have : m = 2 := index_eq h2 hi (by norm_num) (fun i => by rw [hall i])
      (fun k hk => by have := hk 0; rwa [hall 0] at this)
    simp [this]

lemma mem_of {n r : ℕ} {b : Fin r → ℕ} (h : IsCYPair n r b) {L : ℕ} (hL : 0 < L)
    (h1 : ∀ i, b i ∣ L) (i : Fin r) (hi : b i = L) : L ∈ indices n :=
  ⟨r, b, h, (isIndex_iff h.1 L).mpr ⟨⟨hL, h1⟩, fun k hk h' =>
    Nat.le_of_dvd hk (hi ▸ h' i)⟩⟩

lemma sylv_ge (k : ℕ) : 2 ≤ sylv k := by
  induction k with
  | zero => simp [sylv]
  | succ k ih =>
    have : 0 < sylv k * (sylv k - 1) := Nat.mul_pos (by omega) (by omega)
    simp only [sylv]; omega

lemma sylv_dvd (n i : ℕ) (h : i ≤ n) : sylv i ∣ sylv (n + 1) - 1 := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [sylv]
  | succ n ih =>
    have e : sylv (n + 1 + 1) - 1 = sylv (n + 1) * (sylv (n + 1) - 1) := by
      rw [sylv]; simp
    rw [e]
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · exact Dvd.dvd.mul_left (ih (by omega)) _
    · obtain rfl : i = n + 1 := by omega
      exact Dvd.intro _ rfl

lemma sylv_sum (n : ℕ) :
    ∑ i : Fin (n + 1), 1 / (sylv i : ℚ) + 1 / ((sylv (n + 1) - 1 : ℕ) : ℚ) = 1 := by
  induction n with
  | zero => simp [sylv]; norm_num
  | succ n ih =>
    have hg := sylv_ge (n + 1)
    have e : sylv (n + 1 + 1) - 1 = sylv (n + 1) * (sylv (n + 1) - 1) := by
      rw [sylv]; simp
    rw [Fin.sum_univ_castSucc, e]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (sylv (n + 1) : ℚ) ≠ 0 := by positivity
    have h2 : ((sylv (n + 1) - 1 : ℕ) : ℚ) ≠ 0 := by
      have : sylv (n + 1) - 1 ≠ 0 := by omega
      exact_mod_cast this
    have h3 : ((sylv (n + 1) - 1 : ℕ) : ℚ) = sylv (n + 1) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h4 : 1 / (sylv (n + 1) : ℚ) + 1 / ((sylv (n + 1) * (sylv (n + 1) - 1) : ℕ) : ℚ) =
        1 / ((sylv (n + 1) - 1 : ℕ) : ℚ) := by
      push_cast
      rw [h3] at h2 ⊢
      field_simp
      ring
    linarith

lemma liu (n : ℕ) : sylv (n + 1) - 1 ∈ indices n := by
  have hg := sylv_ge (n + 1)
  have hg3 : 3 ≤ sylv (n + 1) := by
    have := sylv_ge n
    have : 2 * 1 ≤ sylv n * (sylv n - 1) := Nat.mul_le_mul this (by omega)
    simp only [sylv]; omega
  let b : Fin (n + 2) → ℕ := Fin.snoc (fun i : Fin (n + 1) => sylv i) (sylv (n + 1) - 1)
  have hb1 : ∀ i : Fin (n + 1), b i.castSucc = sylv i := fun i => by simp [b]
  have hb2 : b (Fin.last _) = sylv (n + 1) - 1 := by simp [b]
  have hb : ∀ i, 2 ≤ b i := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hb2]; omega
    · rw [hb1]; exact sylv_ge _
  refine mem_of (b := b) ⟨hb, ?_⟩ (by omega) ?_ (Fin.last _) hb2
  · have := sylv_sum n
    rw [Fin.sum_univ_castSucc]
    simp only [hb1, hb2, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast at this ⊢
    linarith
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hb2]
    · rw [hb1]; exact sylv_dvd n i (by omega)

end KA2209

open KA2209 OMA.S_arxiv_2209_04597_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597_c2.main := by
  refine ⟨Set.Subset.antisymm (fun m hm => dim_one hm) ?_, ⟨?_, fun m hm => dim_two_bound hm⟩, fun n _ => liu n⟩
  · rintro m (rfl | rfl | rfl | rfl)
    · exact mem_of (n := 1) (b := ![2, 2, 2, 2])
        ⟨by decide, by simp [Fin.sum_univ_succ]; norm_num⟩ (by norm_num) (by decide) 0 rfl
    · exact mem_of (n := 1) (b := ![3, 3, 3])
        ⟨by decide, by simp [Fin.sum_univ_succ]; norm_num⟩ (by norm_num) (by decide) 0 rfl
    · exact mem_of (n := 1) (b := ![2, 4, 4])
        ⟨by decide, by simp [Fin.sum_univ_succ]; norm_num⟩ (by norm_num) (by decide) 1 rfl
    · exact mem_of (n := 1) (b := ![2, 3, 6])
        ⟨by decide, by simp [Fin.sum_univ_succ]; norm_num⟩ (by norm_num) (by decide) 2 rfl
  · exact liu 2
