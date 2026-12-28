import OMAStatements.S_mo_361395_c2
import Mathlib

namespace OMA.MO361395C2

open OMA.S_mo_361395_c2

open OMA.S_mo_361395_c2

def stpP (p q t : ℕ) : ℕ := if t ≤ q then p else p + t - q

def stpQ (d q t : ℕ) : ℕ := if t ≤ q then q + d - 2 * t else d - t

def pq (d : ℕ) (x : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => (stpP (pq d x k).1 (pq d x k).2 (x k), stpQ d (pq d x k).2 (x k))

theorem pq_succ1 (d : ℕ) (x : ℕ → ℕ) (k : ℕ) :
    (pq d x (k + 1)).1 = stpP (pq d x k).1 (pq d x k).2 (x k) := rfl

theorem pq_succ2 (d : ℕ) (x : ℕ → ℕ) (k : ℕ) :
    (pq d x (k + 1)).2 = stpQ d (pq d x k).2 (x k) := rfl

theorem pq_congr (d : ℕ) (x y : ℕ → ℕ) : ∀ k, (∀ i < k, x i = y i) → pq d x k = pq d y k := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro h
    have e := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    show (stpP (pq d x k).1 (pq d x k).2 (x k), stpQ d (pq d x k).2 (x k)) =
      (stpP (pq d y k).1 (pq d y k).2 (y k), stpQ d (pq d y k).2 (y k))
    rw [e, h k (Nat.lt_succ_self k)]

theorem ar_rank (d p q t S K : ℕ) (ht : t ≤ d) (h : 2 * S + q = K + p) :
    2 * (S + t) + stpQ d q t = K + d + stpP p q t := by
  simp only [stpP, stpQ] at *
  split_ifs at * <;> omega

theorem ar_comp (d p q p' q' t s : ℕ) (ht : t ≤ d) (hs : s ≤ d) (hsum : p + q = p' + q')
    (hmin : min t q = min s q') :
    stpP p q t + stpQ d q t = stpP p' q' s + stpQ d q' s ∧
      (stpP p q t ≤ stpP p' q' s → p ≤ p' ∧ t ≤ s) := by
  simp only [stpP, stpQ] at *
  split_ifs at * <;> omega

theorem ar_up_row (d p q t : ℕ) (ht : t ≤ d) (h : t < q) :
    stpP (p + 1) (q - 1) t = stpP p q t + 1 ∧ stpQ d (q - 1) t + 1 = stpQ d q t ∧
      min t (q - 1) = min t q := by
  simp only [stpP, stpQ] at *
  split_ifs at * <;> omega

theorem ar_up_col (d p q t : ℕ) (h : q ≤ t) (hpos : 0 < stpQ d q t) (ht : t ≤ d) :
    t + 1 ≤ d ∧ stpP p q (t + 1) = stpP p q t + 1 ∧ stpQ d q (t + 1) + 1 = stpQ d q t ∧
      min (t + 1) q = min t q := by
  simp only [stpP, stpQ] at *
  split_ifs at * <;> omega

theorem ar_dn_row (d p q t : ℕ) (ht : t ≤ d) (h : t ≤ q) (hpos : 0 < stpP p q t) :
    0 < p ∧ stpP (p - 1) (q + 1) t + 1 = stpP p q t ∧ stpQ d (q + 1) t = stpQ d q t + 1 ∧
      min t (q + 1) = min t q := by
  simp only [stpP, stpQ] at *
  split_ifs at * <;> omega

theorem ar_dn_col (d p q t : ℕ) (ht : t ≤ d) (h : q < t) :
    t - 1 ≤ d ∧ stpP p q (t - 1) + 1 = stpP p q t ∧ stpQ d q (t - 1) = stpQ d q t + 1 ∧
      min (t - 1) q = min t q := by
  simp only [stpP, stpQ] at *
  split_ifs at * <;> omega

theorem rank_lem (d : ℕ) (x : ℕ → ℕ) : ∀ k, (∀ i < k, x i ≤ d) →
    2 * (∑ i ∈ Finset.range k, x i) + (pq d x k).2 = k * d + (pq d x k).1 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [pq]
  | succ k ih =>
    intro h
    have e := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [Finset.sum_range_succ, pq_succ1, pq_succ2, add_one_mul]
    exact ar_rank d _ _ _ _ _ (h k (Nat.lt_succ_self k)) e

def sameBot (d k : ℕ) (x y : ℕ → ℕ) : Prop :=
  ∀ i < k, min (x i) (pq d x i).2 = min (y i) (pq d y i).2

theorem sameBot_trans {d k : ℕ} {x y z : ℕ → ℕ} (h1 : sameBot d k x y) (h2 : sameBot d k y z) :
    sameBot d k x z := fun i hi => (h1 i hi).trans (h2 i hi)

theorem comp_lem (d : ℕ) (x y : ℕ → ℕ) : ∀ k, (∀ i < k, x i ≤ d) → (∀ i < k, y i ≤ d) →
    sameBot d k x y →
    (pq d x k).1 + (pq d x k).2 = (pq d y k).1 + (pq d y k).2 ∧
      ((pq d x k).1 ≤ (pq d y k).1 → ∀ i < k, x i ≤ y i) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _
    exact ⟨rfl, fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro hx hy hb
    obtain ⟨h1, h2⟩ := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
      (fun i hi => hy i (Nat.lt_succ_of_lt hi)) (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    obtain ⟨h3, h4⟩ := ar_comp d _ _ _ _ _ _ (hx k (Nat.lt_succ_self k))
      (hy k (Nat.lt_succ_self k)) h1 (hb k (Nat.lt_succ_self k))
    refine ⟨h3, fun hle i hi => ?_⟩
    obtain ⟨h5, h6⟩ := h4 hle
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
    · exact h2 h5 i hlt
    · rw [heq]
      exact h6

theorem up_lem (d : ℕ) : ∀ k (x : ℕ → ℕ), (∀ i < k, x i ≤ d) → 0 < (pq d x k).2 →
    ∃ y : ℕ → ℕ, (∀ i, k ≤ i → y i = x i) ∧ (∀ i < k, y i ≤ d) ∧ sameBot d k y x ∧
      (pq d y k).1 = (pq d x k).1 + 1 ∧ (pq d y k).2 + 1 = (pq d x k).2 := by
  intro k
  induction k with
  | zero =>
    intro x _ h
    exact absurd h (lt_irrefl 0)
  | succ k ih =>
    intro x hx hpos
    have hxk := hx k (Nat.lt_succ_self k)
    rcases Nat.lt_or_ge (x k) (pq d x k).2 with hlt | hge
    · obtain ⟨y, hy1, hy2, hy3, hy4, hy5⟩ :=
        ih x (fun i hi => hx i (Nat.lt_succ_of_lt hi)) (by omega)
      have hyk : y k = x k := hy1 k le_rfl
      obtain ⟨a1, a2, a3⟩ := ar_up_row d (pq d x k).1 (pq d x k).2 (x k) hxk hlt
      have e2 : (pq d y k).2 = (pq d x k).2 - 1 := by omega
      refine ⟨y, fun i hi => hy1 i (by omega), ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact hy2 i h
        · rw [h, hyk]
          exact hxk
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact hy3 i h
        · rw [h, hyk, e2]
          exact a3
      · rw [pq_succ1, pq_succ1, hyk, hy4, e2]
        exact a1
      · rw [pq_succ2, pq_succ2, hyk, e2]
        exact a2
    · rw [pq_succ2] at hpos
      obtain ⟨a0, a1, a2, a3⟩ := ar_up_col d (pq d x k).1 (pq d x k).2 (x k) hge hpos hxk
      have hc : ∀ j, j ≤ k → pq d (Function.update x k (x k + 1)) j = pq d x j := by
        intro j hj
        apply pq_congr
        intro i hi
        exact Function.update_of_ne (by omega) _ _
      refine ⟨Function.update x k (x k + 1), ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact Function.update_of_ne (by omega) _ _
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [Function.update_of_ne (show i ≠ k by omega)]
          exact hx i (Nat.lt_succ_of_lt h)
        · rw [h, Function.update_self]
          exact a0
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [Function.update_of_ne (show i ≠ k by omega), hc i (by omega)]
        · rw [h, Function.update_self, hc k le_rfl]
          exact a3
      · rw [pq_succ1, pq_succ1, hc k le_rfl, Function.update_self]
        exact a1
      · rw [pq_succ2, pq_succ2, hc k le_rfl, Function.update_self]
        exact a2

theorem dn_lem (d : ℕ) : ∀ k (x : ℕ → ℕ), (∀ i < k, x i ≤ d) → 0 < (pq d x k).1 →
    ∃ y : ℕ → ℕ, (∀ i, k ≤ i → y i = x i) ∧ (∀ i < k, y i ≤ d) ∧ sameBot d k y x ∧
      (pq d y k).1 + 1 = (pq d x k).1 ∧ (pq d y k).2 = (pq d x k).2 + 1 := by
  intro k
  induction k with
  | zero =>
    intro x _ h
    exact absurd h (lt_irrefl 0)
  | succ k ih =>
    intro x hx hpos
    have hxk := hx k (Nat.lt_succ_self k)
    rw [pq_succ1] at hpos
    rcases Nat.lt_or_ge (pq d x k).2 (x k) with hgt | hle
    · obtain ⟨a0, a1, a2, a3⟩ := ar_dn_col d (pq d x k).1 (pq d x k).2 (x k) hxk hgt
      have hc : ∀ j, j ≤ k → pq d (Function.update x k (x k - 1)) j = pq d x j := by
        intro j hj
        apply pq_congr
        intro i hi
        exact Function.update_of_ne (by omega) _ _
      refine ⟨Function.update x k (x k - 1), ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact Function.update_of_ne (by omega) _ _
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [Function.update_of_ne (show i ≠ k by omega)]
          exact hx i (Nat.lt_succ_of_lt h)
        · rw [h, Function.update_self]
          exact a0
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [Function.update_of_ne (show i ≠ k by omega), hc i (by omega)]
        · rw [h, Function.update_self, hc k le_rfl]
          exact a3
      · rw [pq_succ1, pq_succ1, hc k le_rfl, Function.update_self]
        exact a1
      · rw [pq_succ2, pq_succ2, hc k le_rfl, Function.update_self]
        exact a2
    · obtain ⟨a0, a1, a2, a3⟩ := ar_dn_row d (pq d x k).1 (pq d x k).2 (x k) hxk hle hpos
      obtain ⟨y, hy1, hy2, hy3, hy4, hy5⟩ :=
        ih x (fun i hi => hx i (Nat.lt_succ_of_lt hi)) a0
      have hyk : y k = x k := hy1 k le_rfl
      have e1 : (pq d y k).1 = (pq d x k).1 - 1 := by omega
      refine ⟨y, fun i hi => hy1 i (by omega), ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact hy2 i h
        · rw [h, hyk]
          exact hxk
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact hy3 i h
        · rw [h, hyk, hy5]
          exact a3
      · rw [pq_succ1, pq_succ1, hyk, e1, hy5]
        exact a1
      · rw [pq_succ2, pq_succ2, hyk, hy5]
        exact a2

theorem down_all (d k : ℕ) : ∀ n (x : ℕ → ℕ), (∀ i < k, x i ≤ d) → (pq d x k).1 = n →
    ∃ y : ℕ → ℕ, (∀ i < k, y i ≤ d) ∧ sameBot d k y x ∧ (pq d y k).1 = 0 ∧
      (pq d y k).2 = (pq d x k).1 + (pq d x k).2 := by
  intro n
  induction n with
  | zero =>
    intro x hx h
    exact ⟨x, hx, fun _ _ => rfl, h, by omega⟩
  | succ n ih =>
    intro x hx h
    obtain ⟨y, _, hy2, hy3, hy4, hy5⟩ := dn_lem d k x hx (by omega)
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := ih y hy2 (by omega)
    exact ⟨z, hz1, sameBot_trans hz2 hy3, hz3, by omega⟩

theorem up_all (d k : ℕ) : ∀ j (x : ℕ → ℕ), (∀ i < k, x i ≤ d) → j ≤ (pq d x k).2 →
    ∃ y : ℕ → ℕ, (∀ i < k, y i ≤ d) ∧ sameBot d k y x ∧ (pq d y k).1 = (pq d x k).1 + j ∧
      (pq d y k).2 + j = (pq d x k).2 := by
  intro j
  induction j with
  | zero =>
    intro x hx _
    exact ⟨x, hx, fun _ _ => rfl, rfl, rfl⟩
  | succ j ih =>
    intro x hx h
    obtain ⟨y, _, hy2, hy3, hy4, hy5⟩ := up_lem d k x hx (by omega)
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := ih y hy2 (by omega)
    exact ⟨z, hz1, sameBot_trans hz2 hy3, by omega, by omega⟩

theorem mid_exists (d k : ℕ) (x : ℕ → ℕ) (hx : ∀ i < k, x i ≤ d) :
    ∃ y : ℕ → ℕ, (∀ i < k, y i ≤ d) ∧ sameBot d k y x ∧
      ∑ i ∈ Finset.range k, y i = k * d / 2 := by
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := down_all d k _ x hx rfl
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := up_all d k ((pq d y k).2 / 2) y hy1 (Nat.div_le_self _ _)
  refine ⟨z, hz1, sameBot_trans hz2 hy2, ?_⟩
  have hr := rank_lem d z k hz1
  generalize k * d = K at hr ⊢
  omega

def E0 (k : ℕ) (x : Fin k → ℕ) : ℕ → ℕ := fun i => if h : i < k then x ⟨i, h⟩ else 0

def botF (d k : ℕ) (x : Fin k → ℕ) : Fin k → ℕ := fun i => min (x i) (pq d (E0 k x) i).2

theorem E0_lt (k : ℕ) (x : Fin k → ℕ) {i : ℕ} (hi : i < k) : E0 k x i = x ⟨i, hi⟩ := by
  unfold E0
  exact dif_pos hi

theorem E0_apply (k : ℕ) (x : Fin k → ℕ) (i : Fin k) : E0 k x i = x i := E0_lt k x i.2

theorem E0_sum (k : ℕ) (x : Fin k → ℕ) : ∑ i ∈ Finset.range k, E0 k x i = ∑ i : Fin k, x i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => E0_apply k x i)

theorem E0_box (d k : ℕ) (x : Fin k → ℕ) (hx : ∀ i, x i ≤ d) : ∀ i < k, E0 k x i ≤ d := by
  intro i hi
  rw [E0_lt k x hi]
  exact hx _

theorem bot_of_same (d k : ℕ) (x y : Fin k → ℕ) (h : sameBot d k (E0 k x) (E0 k y)) :
    botF d k x = botF d k y := by
  funext i
  have h1 := h i i.2
  rw [E0_lt k x i.2, E0_lt k y i.2] at h1
  exact h1

theorem same_of_bot (d k : ℕ) (x y : Fin k → ℕ) (h : botF d k x = botF d k y) :
    sameBot d k (E0 k x) (E0 k y) := by
  intro i hi
  have h1 := congrFun h ⟨i, hi⟩
  rw [E0_lt k x hi, E0_lt k y hi]
  exact h1

theorem mid_fin (d k : ℕ) (x : Fin k → ℕ) (hx : ∀ i, x i ≤ d) :
    ∃ m : Fin k → ℕ, (∀ i, m i ≤ d) ∧ ∑ i, m i = k * d / 2 ∧ botF d k m = botF d k x := by
  obtain ⟨y, hy1, hy2, hy3⟩ := mid_exists d k (E0 k x) (E0_box d k x hx)
  have hE : ∀ i, i < k → E0 k (fun i : Fin k => y i) i = y i := by
    intro i hi
    rw [E0_lt k _ hi]
  have hpq : ∀ j, j ≤ k → pq d (E0 k (fun i : Fin k => y i)) j = pq d y j :=
    fun j hj => pq_congr d _ _ j (fun i hi => hE i (by omega))
  refine ⟨fun i => y i, fun i => hy1 i i.2, ?_, ?_⟩
  · rw [← hy3]
    exact Fin.sum_univ_eq_sum_range y k
  · apply bot_of_same
    intro i hi
    rw [hE i hi, hpq i hi.le]
    exact hy2 i hi

theorem key_eq (k : ℕ) (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (u v : Fin k → ℕ)
    (huv : ∀ i, u i ≤ v i) (hsum : ∑ i, a i * u i = ∑ i, a i * v i) : u = v := by
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hlt : ∑ i, a i * u i < ∑ i, a i * v i :=
    Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (huv j))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (lt_of_le_of_ne (huv i) hi) (ha i)⟩
  omega

theorem clause1 (k d : ℕ) (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (c : ℕ) :
    count a d c ≤ mid k d := by
  classical
  obtain ⟨B, hBmem⟩ : ∃ B : Finset (Fin k → ℕ), ∀ x : Fin k → ℕ, x ∈ B ↔ ∀ i, x i ≤ d :=
    ⟨Fintype.piFinset (fun _ => Finset.range (d + 1)), fun x => by
      simp [Fintype.mem_piFinset]⟩
  have ec : count a d c =
      ({x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}).ncard := rfl
  have em : mid k d = ({x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, x i = k * d / 2}).ncard := rfl
  have e1 : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c} =
      ↑(B.filter (fun x => ∑ i, a i * x i = c)) := by
    ext x
    simp [hBmem]
  have e2 : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, x i = k * d / 2} =
      ↑(B.filter (fun x => ∑ i, x i = k * d / 2)) := by
    ext x
    simp [hBmem]
  rw [ec, em, e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine le_trans (Finset.card_le_card_of_injOn (botF d k)
    (t := (B.filter (fun x => ∑ i, x i = k * d / 2)).image (botF d k)) ?_ ?_) Finset.card_image_le
  · intro x hx
    have hx' := Finset.mem_filter.1 hx
    obtain ⟨m, hm1, hm2, hm3⟩ := mid_fin d k x ((hBmem x).1 hx'.1)
    exact Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨(hBmem m).2 hm1, hm2⟩, hm3⟩
  · intro x hx y hy hxy
    have hx' := Finset.mem_filter.1 hx
    have hy' := Finset.mem_filter.1 hy
    have hbx := E0_box d k x ((hBmem x).1 hx'.1)
    have hby := E0_box d k y ((hBmem y).1 hy'.1)
    have hs := same_of_bot d k x y hxy
    rcases le_total (pq d (E0 k x) k).1 (pq d (E0 k y) k).1 with h | h
    · have hc := (comp_lem d (E0 k x) (E0 k y) k hbx hby hs).2 h
      refine key_eq k a ha x y (fun i => ?_) (hx'.2.trans hy'.2.symm)
      have h3 := hc i i.2
      rw [E0_apply, E0_apply] at h3
      exact h3
    · have hc := (comp_lem d (E0 k y) (E0 k x) k hby hbx (fun i hi => (hs i hi).symm)).2 h
      refine (key_eq k a ha y x (fun i => ?_) (hy'.2.trans hx'.2.symm)).symm
      have h3 := hc i i.2
      rw [E0_apply, E0_apply] at h3
      exact h3

theorem clause3 (d : ℕ) (hd : 4 ≤ d) (C : ℝ) :
    ∃ k c : ℕ, C * 2 ^ k < (count (fun i : Fin k => d * 2 ^ (i.val + 1)) d c : ℝ) := by
  classical
  have hd1 : (1 : ℝ) < ((d : ℝ) + 1) / 4 := by
    have h4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * d) hd1
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk
  obtain ⟨B, hBmem, hBcard⟩ : ∃ B : Finset (Fin k → ℕ),
      (∀ x : Fin k → ℕ, x ∈ B ↔ ∀ i, x i ≤ d) ∧ B.card = (d + 1) ^ k :=
    ⟨Fintype.piFinset (fun _ => Finset.range (d + 1)),
      fun x => by simp [Fintype.mem_piFinset], by simp⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin k → ℕ) → ℕ, ∀ x, g x = ∑ i : Fin k, 2 ^ (i : ℕ) * x i :=
    ⟨_, fun _ => rfl⟩
  have hgeo : ∑ i : Fin k, 2 ^ (i : ℕ) < 2 ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) k]
    exact Nat.geomSum_lt (le_refl 2) (fun i hi => Finset.mem_range.1 hi)
  have hmaps : ∀ x ∈ B, g x ∈ Finset.range (d * 2 ^ k) := by
    intro x hx
    rw [hBmem] at hx
    rw [Finset.mem_range, hg]
    calc ∑ i : Fin k, 2 ^ (i : ℕ) * x i ≤ ∑ i : Fin k, 2 ^ (i : ℕ) * d :=
          Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hx i))
      _ = (∑ i : Fin k, 2 ^ (i : ℕ)) * d := by rw [Finset.sum_mul]
      _ < 2 ^ k * d := mul_lt_mul_of_pos_right hgeo (by omega)
      _ = d * 2 ^ k := Nat.mul_comm _ _
  have hlt : (Finset.range (d * 2 ^ k)).card • (C * 2 ^ k) < ((B.card : ℕ) : ℝ) := by
    rw [Finset.card_range, hBcard, nsmul_eq_mul]
    push_cast
    have e4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
      rw [← mul_pow]
      norm_num
    rw [e4] at hk
    calc (d : ℝ) * 2 ^ k * (C * 2 ^ k) = C * d * (2 ^ k * 2 ^ k) := by ring
      _ < ((d : ℝ) + 1) ^ k := hk
  obtain ⟨m, _, hcard⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to hmaps hlt
  refine ⟨k, 2 * d * m, ?_⟩
  have ec : count (fun i : Fin k => d * 2 ^ (i.val + 1)) d (2 * d * m) =
      ({x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, d * 2 ^ (i.val + 1) * x i = 2 * d * m}).ncard := rfl
  have eset : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, d * 2 ^ (i.val + 1) * x i = 2 * d * m} =
      ↑(B.filter (fun x => g x = m)) := by
    ext x
    have e : ∑ i : Fin k, d * 2 ^ (i.val + 1) * x i = 2 * d * g x := by
      rw [hg, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hBmem, e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Nat.eq_of_mul_eq_mul_left (by omega) h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h2]⟩
  rw [ec, eset, Set.ncard_coe_finset]
  exact hcard

theorem main' : 
    (∀ (k d : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i) → ∀ c, count a d c ≤ mid k d) ∧
    (∀ k d : ℕ, 1 ≤ d → ∃ a : Fin k → ℕ,
      (∀ i, 1 ≤ a i ∧ a i ≤ d * 2 ^ (i.val + 1)) ∧ ∃ c, count a d c = mid k d) ∧
    (∀ d : ℕ, 4 ≤ d → ∀ C : ℝ, ∃ k c : ℕ,
      C * 2 ^ k < (count (fun i : Fin k => d * 2 ^ (i.val + 1)) d c : ℝ))
    := by
  refine ⟨fun k d a ha c => clause1 k d a ha c, fun k d hd => ?_, fun d hd C => clause3 d hd C⟩
  refine ⟨fun _ => 1, fun i => ⟨le_rfl, Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by positivity))⟩,
    k * d / 2, ?_⟩
  simp only [count, mid, one_mul]

end OMA.MO361395C2

theorem OMA.solution : type_of% @OMA.S_mo_361395_c2.main := by
  exact OMA.MO361395C2.main'
