import OMAStatements.S_oeis_a301674_c2
import Mathlib

namespace OMA.OEISA301674C2

open OMA.S_oeis_a301674_c2

open OMA.S_oeis_a301674_c2

def G (p : ℕ × ℕ) : ℤ := (-1) ^ p.2 * (Nat.choose p.1 p.2 : ℤ)

def F (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) * (-1) ^ p.2 * (Nat.choose p.1 p.2 : ℤ)

def U (n : ℕ) : ℤ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G p

def V (n : ℕ) : ℤ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p

theorem VA (n : ℕ) : A076118 n = V n := by
  unfold A076118 V
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem split2 (f : ℕ × ℕ → ℤ) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1 + 1), f p
      = f (0, n + 1 + 1) + f (n + 1 + 1, 0)
        + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f (p.1 + 1, p.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [add_assoc]

theorem Gss (i j : ℕ) : G (i + 1, j + 1) = G (i, j + 1) - G (i, j) := by
  show (-1 : ℤ) ^ (j + 1) * ((Nat.choose (i + 1) (j + 1) : ℕ) : ℤ)
    = (-1) ^ (j + 1) * ((Nat.choose i (j + 1) : ℕ) : ℤ) - (-1) ^ j * ((Nat.choose i j : ℕ) : ℤ)
  rw [Nat.choose_succ_succ', pow_succ]
  push_cast
  ring

theorem Fss (i j : ℕ) :
    F (i + 1, j + 1) = F (i, j + 1) + G (i, j + 1) - F (i, j) - G (i, j) := by
  show ((i + 1 : ℕ) : ℤ) * (-1) ^ (j + 1) * ((Nat.choose (i + 1) (j + 1) : ℕ) : ℤ)
    = (i : ℤ) * (-1) ^ (j + 1) * ((Nat.choose i (j + 1) : ℕ) : ℤ)
      + (-1) ^ (j + 1) * ((Nat.choose i (j + 1) : ℕ) : ℤ)
      - (i : ℤ) * (-1) ^ j * ((Nat.choose i j : ℕ) : ℤ) - (-1) ^ j * ((Nat.choose i j : ℕ) : ℤ)
  rw [Nat.choose_succ_succ', pow_succ]
  push_cast
  ring

theorem Urec (n : ℕ) : U (n + 2) = U (n + 1) - U n := by
  have h1 := split2 G n
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), G p
      = G (n + 1, 0) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G (p.1, p.2 + 1) :=
    Finset.Nat.sum_antidiagonal_succ'
  have h3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G (p.1 + 1, p.2 + 1)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G (p.1, p.2 + 1) - ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G p := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p _ => Gss p.1 p.2)
  have g0 : G (0, n + 1 + 1) = 0 := by simp [G]
  have g1 : G (n + 1 + 1, 0) = 1 := by simp [G]
  have g2 : G (n + 1, 0) = 1 := by simp [G]
  show ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1 + 1), G p
    = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), G p - ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G p
  linarith

theorem Vrec (n : ℕ) : V (n + 2) = V (n + 1) - V n + U (n + 1) - U n := by
  have h1 := split2 F n
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), F p
      = F (n + 1, 0) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F (p.1, p.2 + 1) :=
    Finset.Nat.sum_antidiagonal_succ'
  have h2' : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), G p
      = G (n + 1, 0) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G (p.1, p.2 + 1) :=
    Finset.Nat.sum_antidiagonal_succ'
  have h3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F (p.1 + 1, p.2 + 1)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F (p.1, p.2 + 1)
        + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G (p.1, p.2 + 1)
        - ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p - ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G p := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p _ => Fss p.1 p.2)
  have f0 : F (0, n + 1 + 1) = 0 := by simp [F]
  have f1 : F (n + 1 + 1, 0) = (n : ℤ) + 2 := by
    show ((n + 1 + 1 : ℕ) : ℤ) * (-1) ^ 0 * ((Nat.choose (n + 1 + 1) 0 : ℕ) : ℤ) = (n : ℤ) + 2
    rw [Nat.choose_zero_right]
    push_cast
    ring
  have f2 : F (n + 1, 0) = (n : ℤ) + 1 := by
    show ((n + 1 : ℕ) : ℤ) * (-1) ^ 0 * ((Nat.choose (n + 1) 0 : ℕ) : ℤ) = (n : ℤ) + 1
    rw [Nat.choose_zero_right]
    push_cast
    ring
  have g2 : G (n + 1, 0) = 1 := by simp [G]
  show ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1 + 1), F p
    = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), F p - ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), G p - ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G p
  linarith

theorem step (m : ℕ) (q : ℤ) (u0 : U m = 1) (u1 : U (m + 1) = 1) (v0 : V m = 2 * q)
    (v1 : V (m + 1) = 4 * q + 1) :
    U (m + 6) = 1 ∧ U (m + 7) = 1 ∧ V (m + 2) = 2 * q + 1 ∧ V (m + 3) = -2 * q - 1 ∧
      V (m + 4) = -4 * q - 3 ∧ V (m + 5) = -2 * q - 2 ∧ V (m + 6) = 2 * q + 2 ∧
      V (m + 7) = 4 * q + 5 ∧ V (m + 8) = 2 * q + 3 := by
  have e2 := Urec m
  have e3 := Urec (m + 1)
  have e4 := Urec (m + 2)
  have e5 := Urec (m + 3)
  have e6 := Urec (m + 4)
  have e7 := Urec (m + 5)
  have f2 := Vrec m
  have f3 := Vrec (m + 1)
  have f4 := Vrec (m + 2)
  have f5 := Vrec (m + 3)
  have f6 := Vrec (m + 4)
  have f7 := Vrec (m + 5)
  have f8 := Vrec (m + 6)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e3 e4 e5 e6 e7 f3 f4 f5 f6 f7 f8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem UV (q : ℕ) :
    U (6 * q) = 1 ∧ U (6 * q + 1) = 1 ∧ V (6 * q) = 2 * (q : ℤ) ∧
      V (6 * q + 1) = 4 * (q : ℤ) + 1 := by
  induction q with
  | zero => decide +kernel
  | succ q ih =>
    obtain ⟨u0, u1, v0, v1⟩ := ih
    obtain ⟨h1, h2, -, -, -, -, h7, h8, -⟩ := step (6 * q) q u0 u1 v0 v1
    have e : 6 * (q + 1) = 6 * q + 6 := by ring
    rw [e]
    show U (6 * q + 6) = 1 ∧ U (6 * q + 7) = 1 ∧ V (6 * q + 6) = _ ∧ V (6 * q + 7) = _
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [h7]
      push_cast
      ring
    · rw [h8]
      push_cast
      ring

theorem arec (n : ℕ) :
    a (n + 9) = -a (n + 8) + 2 * a (n + 6) + 2 * a (n + 5) - a (n + 3) - a (n + 2) := by
  simp only [a]

theorem astep (m : ℕ) (q : ℤ) (h2 : a (m + 2) = 28 * q + 8) (h3 : a (m + 3) = 24 * q + 14)
    (h4 : a (m + 4) = 28 * q + 16) (h5 : a (m + 5) = 28 * q + 26)
    (h6 : a (m + 6) = 24 * q + 22) (h7 : a (m + 7) = 28 * q + 34)
    (h8 : a (m + 8) = 28 * q + 36) :
    a (m + 9) = 24 * q + 38 ∧ a (m + 10) = 28 * q + 44 ∧ a (m + 11) = 28 * q + 54 ∧
      a (m + 12) = 24 * q + 46 ∧ a (m + 13) = 28 * q + 62 ∧ a (m + 14) = 28 * q + 64 := by
  have r9 := arec m
  have r10 := arec (m + 1)
  have r11 := arec (m + 2)
  have r12 := arec (m + 3)
  have r13 := arec (m + 4)
  have r14 := arec (m + 5)
  simp only [Nat.add_assoc, Nat.reduceAdd] at r10 r11 r12 r13 r14
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem Pa (q : ℕ) :
    a (6 * q + 2) = 28 * (q : ℤ) + 8 ∧ a (6 * q + 3) = 24 * (q : ℤ) + 14 ∧
      a (6 * q + 4) = 28 * (q : ℤ) + 16 ∧ a (6 * q + 5) = 28 * (q : ℤ) + 26 ∧
      a (6 * q + 6) = 24 * (q : ℤ) + 22 ∧ a (6 * q + 7) = 28 * (q : ℤ) + 34 ∧
      a (6 * q + 8) = 28 * (q : ℤ) + 36 := by
  induction q with
  | zero => decide +kernel
  | succ q ih =>
    obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := ih
    obtain ⟨k9, k10, k11, k12, k13, k14⟩ := astep (6 * q) q h2 h3 h4 h5 h6 h7 h8
    have e : 6 * (q + 1) = 6 * q + 6 := by ring
    rw [e]
    show a (6 * q + 8) = _ ∧ a (6 * q + 9) = _ ∧ a (6 * q + 10) = _ ∧ a (6 * q + 11) = _ ∧
      a (6 * q + 12) = _ ∧ a (6 * q + 13) = _ ∧ a (6 * q + 14) = _
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem main' : 
    ∀ n : ℕ, 2 ≤ n →
    9 * a n = 40 * (n : ℤ) - 18 * (-1) ^ n - 6 * (-1) ^ n * A076118 (n + 1) + 6 * A049347 n -
      4 * A049347 (n - 1)
    := by
  intro n hn
  obtain ⟨p, hp⟩ : ∃ p, n = 6 * p + 2 ∨ n = 6 * p + 3 ∨ n = 6 * p + 4 ∨ n = 6 * p + 5 ∨
      n = 6 * p + 6 ∨ n = 6 * p + 7 := ⟨(n - 2) / 6, by omega⟩
  obtain ⟨a2, a3, a4, a5, a6, a7, -⟩ := Pa p
  obtain ⟨u0, u1, v0, v1⟩ := UV p
  obtain ⟨-, -, -, w3, w4, w5, w6, w7, w8⟩ := step (6 * p) p u0 u1 v0 v1
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have hs : (-1 : ℤ) ^ (6 * p + 2) = 1 := Even.neg_one_pow ⟨3 * p + 1, by ring⟩
    have hA1 : A049347 (6 * p + 2) = 0 := by unfold A049347; split_ifs <;> omega
    have hA2 : A049347 (6 * p + 2 - 1) = -1 := by unfold A049347; split_ifs <;> omega
    have hV : A076118 (6 * p + 2 + 1) = -2 * (p : ℤ) - 1 := by rw [VA]; exact w3
    rw [hs, hA1, hA2, hV, a2]
    push_cast
    ring
  · have hs : (-1 : ℤ) ^ (6 * p + 3) = -1 := Odd.neg_one_pow ⟨3 * p + 1, by ring⟩
    have hA1 : A049347 (6 * p + 3) = 1 := by unfold A049347; split_ifs <;> omega
    have hA2 : A049347 (6 * p + 3 - 1) = 0 := by unfold A049347; split_ifs <;> omega
    have hV : A076118 (6 * p + 3 + 1) = -4 * (p : ℤ) - 3 := by rw [VA]; exact w4
    rw [hs, hA1, hA2, hV, a3]
    push_cast
    ring
  · have hs : (-1 : ℤ) ^ (6 * p + 4) = 1 := Even.neg_one_pow ⟨3 * p + 2, by ring⟩
    have hA1 : A049347 (6 * p + 4) = -1 := by unfold A049347; split_ifs <;> omega
    have hA2 : A049347 (6 * p + 4 - 1) = 1 := by unfold A049347; split_ifs <;> omega
    have hV : A076118 (6 * p + 4 + 1) = -2 * (p : ℤ) - 2 := by rw [VA]; exact w5
    rw [hs, hA1, hA2, hV, a4]
    push_cast
    ring
  · have hs : (-1 : ℤ) ^ (6 * p + 5) = -1 := Odd.neg_one_pow ⟨3 * p + 2, by ring⟩
    have hA1 : A049347 (6 * p + 5) = 0 := by unfold A049347; split_ifs <;> omega
    have hA2 : A049347 (6 * p + 5 - 1) = -1 := by unfold A049347; split_ifs <;> omega
    have hV : A076118 (6 * p + 5 + 1) = 2 * (p : ℤ) + 2 := by rw [VA]; exact w6
    rw [hs, hA1, hA2, hV, a5]
    push_cast
    ring
  · have hs : (-1 : ℤ) ^ (6 * p + 6) = 1 := Even.neg_one_pow ⟨3 * p + 3, by ring⟩
    have hA1 : A049347 (6 * p + 6) = 1 := by unfold A049347; split_ifs <;> omega
    have hA2 : A049347 (6 * p + 6 - 1) = 0 := by unfold A049347; split_ifs <;> omega
    have hV : A076118 (6 * p + 6 + 1) = 4 * (p : ℤ) + 5 := by rw [VA]; exact w7
    rw [hs, hA1, hA2, hV, a6]
    push_cast
    ring
  · have hs : (-1 : ℤ) ^ (6 * p + 7) = -1 := Odd.neg_one_pow ⟨3 * p + 3, by ring⟩
    have hA1 : A049347 (6 * p + 7) = -1 := by unfold A049347; split_ifs <;> omega
    have hA2 : A049347 (6 * p + 7 - 1) = 1 := by unfold A049347; split_ifs <;> omega
    have hV : A076118 (6 * p + 7 + 1) = 2 * (p : ℤ) + 3 := by rw [VA]; exact w8
    rw [hs, hA1, hA2, hV, a7]
    push_cast
    ring

end OMA.OEISA301674C2

theorem OMA.solution : type_of% @OMA.S_oeis_a301674_c2.main := by
  exact OMA.OEISA301674C2.main'
