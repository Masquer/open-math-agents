import OMAStatements.S_oeis_a288205_c2

-- Upstream: lefttosolve statements/oeis-a288205-c2.lean (declaration OMA.S_oeis_a288205_c2.main)
-- Credit: @TataSatyaPratheek
-- Blocks: blk k = 001 if A036987(k) = 1, else 0001; pre L = blk 0 ++ ... ++ blk (L-1).
-- sr (blk k ++ r) = 001 ++ blk k ++ 0 ++ sr r. Since A036987(0) = A036987(1) = 1,
-- A036987(2q+2) = 0 and A036987(2q+3) = A036987(q+1), the images of blk 0 .. blk L give
-- pre (2L+2) ++ [0]. By induction sr^[M+1] [0,0] = pre L ++ [0] or pre L ++ [0,0] with L ≥ M+1,
-- so letter i of the limit word is letter i of pre (i+1). The 1s of pre are the block ends, at
-- positions |pre (n+1)| - 1, so a(n) = |pre n| = Σ_{k<n} (4 - A036987 k).

namespace OMA.P_oeis_a288205_c2

open OMA.S_oeis_a288205_c2

theorem A_le (k : ℕ) : A036987 k ≤ 1 := by
  unfold A036987
  split <;> omega

theorem A_iff (k : ℕ) : A036987 k = 1 ↔ ∃ m, k + 1 = 2 ^ m := by
  unfold A036987
  constructor
  · intro h
    split at h
    · rename_i hh
      obtain ⟨m, _, hm⟩ := hh
      exact ⟨m, hm⟩
    · omega
  · rintro ⟨m, hm⟩
    rw [if_pos ⟨m, by rw [hm]; exact Nat.lt_two_pow_self, hm⟩]

theorem A_even (L : ℕ) : A036987 (2 * L + 2) = 0 := by
  have h := A_le (2 * L + 2)
  have : A036987 (2 * L + 2) ≠ 1 := by
    rw [Ne, A_iff]
    rintro ⟨m, hm⟩
    cases m with
    | zero => rw [pow_zero] at hm; omega
    | succ m => rw [pow_succ] at hm; omega
  omega

theorem A_odd (L : ℕ) : A036987 (2 * L + 2 + 1) = A036987 (L + 1) := by
  have h1 := A_le (2 * L + 2 + 1)
  have h2 := A_le (L + 1)
  have hiff : A036987 (2 * L + 2 + 1) = 1 ↔ A036987 (L + 1) = 1 := by
    rw [A_iff, A_iff]
    constructor
    · rintro ⟨m, hm⟩
      cases m with
      | zero => rw [pow_zero] at hm; omega
      | succ m => exact ⟨m, by rw [pow_succ] at hm; omega⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + 1, by rw [pow_succ]; omega⟩
  by_cases hc : A036987 (L + 1) = 1
  · rw [hc]; exact hiff.mpr hc
  · have : A036987 (2 * L + 2 + 1) ≠ 1 := fun h => hc (hiff.mp h)
    omega

def blk (k : ℕ) : List ℕ := if A036987 k = 1 then [0, 0, 1] else [0, 0, 0, 1]

def img (k : ℕ) : List ℕ := [0, 0, 1] ++ blk k ++ [0]

def pre (L : ℕ) : List ℕ := (List.range L).flatMap blk

theorem blk0 : blk 0 = [0, 0, 1] := by
  rw [blk, if_pos ((A_iff 0).mpr ⟨0, by norm_num⟩)]

theorem blk1 : blk 1 = [0, 0, 1] := by
  rw [blk, if_pos ((A_iff 1).mpr ⟨1, by norm_num⟩)]

theorem blk_A (L : ℕ) : blk (2 * L + 2) = [0, 0, 0, 1] := by
  rw [blk, if_neg (by rw [A_even]; omega)]

theorem blk_odd (L : ℕ) : blk (2 * L + 2 + 1) = blk (L + 1) := by
  unfold blk
  rw [A_odd]

theorem blk_len (k : ℕ) : (blk k).length = 4 - A036987 k := by
  unfold blk
  have := A_le k
  split <;> simp <;> omega

theorem blk_get (k j : ℕ) : (blk k)[j]? = some 1 ↔ j + 1 = (blk k).length := by
  unfold blk
  split <;> rcases j with _ | _ | _ | _ | j <;> simp <;> omega

theorem pre_zero : pre 0 = [] := by simp [pre]

theorem pre_succ (n : ℕ) : pre (n + 1) = pre n ++ blk n := by
  simp [pre, List.range_succ]

theorem sr00 (r : List ℕ) : sr (0 :: 0 :: r) = [0, 0, 1, 0] ++ sr r := by
  first | rfl | simp [sr]

theorem sr1 (r : List ℕ) : sr (1 :: r) = [0, 1, 0] ++ sr r := by
  first | rfl | simp [sr]

theorem sr01 (r : List ℕ) : sr (0 :: 1 :: r) = 0 :: sr (1 :: r) := by
  first | rfl | simp [sr]

theorem sr0 : sr [0] = [0] := by
  first | rfl | simp [sr]

theorem srnil : sr [] = [] := by
  first | rfl | simp [sr]

theorem sr_blk (k : ℕ) (r : List ℕ) : sr (blk k ++ r) = img k ++ sr r := by
  by_cases h : A036987 k = 1
  · simp only [img, blk, h, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc,
      sr00, sr1]
  · simp only [img, blk, h, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc,
      sr00, sr01, sr1]

theorem sr_flat (ks r : List ℕ) : sr (ks.flatMap blk ++ r) = ks.flatMap img ++ sr r := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, sr_blk, ih, List.append_assoc]

theorem sr_pre (L : ℕ) (t : List ℕ) : sr (pre L ++ t) = (List.range L).flatMap img ++ sr t :=
  sr_flat (List.range L) t

theorem key (L : ℕ) : (List.range (L + 1)).flatMap img = pre (2 * L + 2) ++ [0] := by
  induction L with
  | zero =>
    rw [show 2 * 0 + 2 = 0 + 1 + 1 from rfl, pre_succ (0 + 1), pre_succ 0, pre_zero]
    simp [img, blk0, blk1]
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append, ih,
      show 2 * (L + 1) + 2 = 2 * L + 2 + 1 + 1 by ring, pre_succ (2 * L + 2 + 1),
      pre_succ (2 * L + 2), blk_A, blk_odd]
    simp [img]

theorem iter (M : ℕ) : ∃ L, M + 1 ≤ L ∧
    (sr^[M + 1] [0, 0] = pre L ++ [0] ∨ sr^[M + 1] [0, 0] = pre L ++ [0, 0]) := by
  induction M with
  | zero =>
    refine ⟨1, le_rfl, Or.inl ?_⟩
    show sr [0, 0] = pre (0 + 1) ++ [0]
    rw [pre_succ, pre_zero, blk0, sr00, srnil]
    rfl
  | succ M ih =>
    obtain ⟨L, hL, h⟩ := ih
    obtain ⟨L0, rfl⟩ : ∃ L0, L = L0 + 1 := ⟨L - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    rcases h with h | h
    · refine ⟨2 * L0 + 2, by omega, Or.inr ?_⟩
      rw [h, sr_pre, key, sr0]
      simp
    · refine ⟨2 * L0 + 2 + 1, by omega, Or.inl ?_⟩
      rw [h, sr_pre, key, sr00, srnil, pre_succ (2 * L0 + 2), blk_A]
      simp

theorem pre_prefix (L d : ℕ) : ∃ r, pre (L + d) = pre L ++ r := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r ++ blk (L + d), by rw [← add_assoc, pre_succ, hr, List.append_assoc]⟩

theorem len_ge (n : ℕ) : n ≤ (pre n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pre_succ, List.length_append, blk_len]
    have := A_le n
    omega

theorem len_mono {m n : ℕ} (h : m ≤ n) : (pre m).length ≤ (pre n).length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨r, hr⟩ := pre_prefix m d
  rw [hr, List.length_append]
  omega

theorem letter (i L : ℕ) (t : List ℕ) (h : i + 1 ≤ L) :
    (pre L ++ t)[i]? = (pre (i + 1))[i]? := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨r, hr⟩ := pre_prefix (i + 1) d
  have h1 := len_ge (i + 1)
  rw [hr, List.append_assoc, List.getElem?_append_left (by omega)]

theorem isOne_iff (i : ℕ) : IsOne i ↔ (pre (i + 1))[i]? = some 1 := by
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨L, hL, h⟩ := iter (N + i)
    have := hN (N + i + 1) (by omega)
    rcases h with h | h <;> rw [h, letter i L _ (by omega)] at this <;> exact this
  · intro h
    refine ⟨i + 1, fun M hM => ?_⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    obtain ⟨L, hL, h'⟩ := iter M'
    rcases h' with h' | h' <;> rw [h', letter i L _ (by omega)] <;> exact h

theorem ones (L i : ℕ) : (pre L)[i]? = some 1 ↔ ∃ n < L, i + 1 = (pre (n + 1)).length := by
  induction L generalizing i with
  | zero => simp [pre_zero]
  | succ L ih =>
    have hL : (pre (L + 1)).length = (pre L).length + (blk L).length := by
      rw [pre_succ, List.length_append]
    have hb := blk_len L
    have hA := A_le L
    rw [pre_succ]
    by_cases hi : i < (pre L).length
    · rw [List.getElem?_append_left hi, ih]
      constructor
      · rintro ⟨n, hn, h⟩
        exact ⟨n, by omega, h⟩
      · rintro ⟨n, hn, h⟩
        refine ⟨n, ?_, h⟩
        by_contra hc
        have hnL : n = L := by omega
        rw [hnL] at h
        omega
    · have hi' : (pre L).length ≤ i := by omega
      rw [List.getElem?_append_right hi', blk_get]
      constructor
      · intro h
        exact ⟨L, by omega, by omega⟩
      · rintro ⟨n, hn, h⟩
        by_cases hnL : n < L
        · have := len_mono (show n + 1 ≤ L by omega)
          omega
        · have hnL' : n = L := by omega
          rw [hnL'] at h
          omega

theorem isOne_iff2 (i : ℕ) : IsOne i ↔ ∃ n, i + 1 = (pre (n + 1)).length := by
  rw [isOne_iff, ones]
  constructor
  · rintro ⟨n, _, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    have := len_ge (n + 1)
    exact ⟨n, by omega, h⟩

def pos (n : ℕ) : ℕ := (pre (n + 1)).length - 1

theorem nth_eq (n : ℕ) : Nat.nth IsOne n = pos n := by
  have hfm : StrictMono pos := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold pos
    have h1 := len_ge (n + 1)
    rw [pre_succ (n + 1), List.length_append, blk_len]
    have := A_le (n + 1)
    omega
  have hp : ∀ i, IsOne (pos i) := fun i =>
    (isOne_iff2 _).mpr ⟨i, by unfold pos; have := len_ge (i + 1); omega⟩
  have h0 : ∀ k, IsOne k → k ∈ Set.range pos := by
    intro k hk
    obtain ⟨n, hn⟩ := (isOne_iff2 k).mp hk
    exact ⟨n, by unfold pos; omega⟩
  have hinf : (Set.ofPred IsOne).Infinite := Set.infinite_of_injective_forall_mem hfm.injective hp
  have h := Nat.nth_comp_of_strictMono (n := n) hfm h0 (fun hfi => absurd hfi hinf)
  have htriv : (fun i => IsOne (pos i)) = fun _ => True := funext fun i => eq_true (hp i)
  rw [htriv, Nat.nth_true] at h
  exact h.symm

theorem Sz (n : ℕ) :
    ((pre n).length : ℤ) = ∑ k ∈ Finset.Icc 1 n, (4 - (A036987 (k - 1) : ℤ)) := by
  induction n with
  | zero => simp [pre_zero]
  | succ n ih =>
    rw [pre_succ, List.length_append, Nat.cast_add, ih, Finset.sum_Icc_succ_top (by omega),
      blk_len, Nat.add_sub_cancel]
    have := A_le n
    rw [Nat.cast_sub (by omega : A036987 n ≤ 4)]
    push_cast
    ring

end OMA.P_oeis_a288205_c2

open OMA.P_oeis_a288205_c2 OMA.S_oeis_a288205_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288205_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ha : a (m + 1) = (pre (m + 1)).length := by
    unfold a
    rw [show m + 1 - 1 = m by omega, nth_eq]
    unfold pos
    have := len_ge (m + 1)
    omega
  rw [ha, Sz]
