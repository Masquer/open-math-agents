import OMAStatements.S_mo_140203
import Mathlib

namespace OMA.MO140203

open OMA.S_mo_140203

open OMA.S_mo_140203

theorem om2 (u v : Rat × Rat) : omega2 u v = -omega2 v u ∧ omega2 u u = 0 := by
  constructor
  · simp only [omega2]
    ring
  · simp only [omega2]
    ring

theorem om4 (u v : Rat × Rat × Rat × Rat) : omega4 u v = -omega4 v u ∧ omega4 u u = 0 := by
  constructor
  · simp only [omega4]
    ring
  · simp only [omega4]
    ring

theorem dotJ (g : Rat × Rat) : dot2 g (sympJ g) = 0 := by
  simp only [dot2, sympJ]
  ring

theorem aux1 (a b N : Rat) (hN : N ≠ 0) (h : N = a * a + b * b) :
    a * (a / N) + b * (b / N) = 1 := by
  have e : a * (a / N) + b * (b / N) = (a * a + b * b) / N := by ring
  rw [e, ← h, div_self hN]

theorem aux2 (a b N : Rat) (hN : N ≠ 0) (h : N = a * a + b * b) :
    a / N * -a - b / N * b = -1 := by
  have e : a / N * -a - b / N * b = -((a * a + b * b) / N) := by ring
  rw [e, ← h, div_self hN]

theorem lemA (g : Rat × Rat) (h : 0 < sqNorm2 g) :
    dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1 := by
  have hN : sqNorm2 g ≠ 0 := h.ne'
  exact ⟨aux1 g.1 g.2 (sqNorm2 g) hN rfl, aux2 g.1 g.2 (sqNorm2 g) hN rfl⟩

theorem aux3 (s e n c : Rat) (hc : c ≠ 0) : s / (c * n) * (c * e) = s / n * e := by
  have t : s / (c * n) * (c * e) = s / n * e * (c * c⁻¹) := by ring
  rw [t, mul_inv_cancel₀ hc, mul_one]

theorem pos3 (a b q p : Rat) (ha : 0 < a) (hb : 0 < b) (h : q ≠ 0 ∨ p ≠ 0) :
    0 < sqNorm2 (oscGrad a b q p) := by
  have e : sqNorm2 (oscGrad a b q p) = a * q * (a * q) + b * p * (b * p) := rfl
  rw [e]
  rcases h with hq | hp
  · have h1 : 0 < a * q * (a * q) := mul_self_pos.mpr (mul_ne_zero ha.ne' hq)
    have h2 : 0 ≤ b * p * (b * p) := mul_self_nonneg (b * p)
    linarith
  · have h1 : 0 < b * p * (b * p) := mul_self_pos.mpr (mul_ne_zero hb.ne' hp)
    have h2 : 0 ≤ a * q * (a * q) := mul_self_nonneg (a * q)
    linarith

theorem main' : 
    ((∀ n : Nat, 2 ≤ n → 2 < 2 * n) ∧
     (∀ u v : Rat × Rat, omega2 u v = -omega2 v u ∧ omega2 u u = 0) ∧
     (∀ u v : Rat × Rat × Rat × Rat, omega4 u v = -omega4 v u ∧ omega4 u u = 0) ∧
     (∀ g : Rat × Rat, dot2 g (sympJ g) = 0)) ∧
    ((∀ g : Rat × Rat, 0 < sqNorm2 g →
        dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1) ∧
     (∀ dSigma dE norm c : Rat, 0 < norm → 0 < c →
        (dSigma / norm) * dE = dSigma * (dE / norm) ∧
        (dSigma / (c * norm)) * (c * dE) = (dSigma / norm) * dE)) ∧
    ((∀ a b q p : Rat, 0 < a → 0 < b → (q ≠ 0 ∨ p ≠ 0) →
        0 < sqNorm2 (oscGrad a b q p) ∧
        dot2 (oscGrad a b q p) (sympJ (oscGrad a b q p)) = 0 ∧
        gelfandLeray (oscGrad a b q p) (sympJ (oscGrad a b q p)) = -1) ∧
     (oscH 1 4 2 0 = 2 ∧ oscH 1 4 0 1 = 2 ∧
      sqNorm2 (oscGrad 1 4 2 0) = 4 ∧ sqNorm2 (oscGrad 1 4 0 1) = 16 ∧
      gelfandLeray (oscGrad 1 4 2 0) (sympJ (oscGrad 1 4 2 0)) = -1 ∧
      gelfandLeray (oscGrad 1 4 0 1) (sympJ (oscGrad 1 4 0 1)) = -1))
    := by
  refine ⟨⟨?_, om2, om4, dotJ⟩, ⟨lemA, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n hn
    omega
  · intro dSigma dE norm c hn hc
    exact ⟨by ring, aux3 dSigma dE norm c hc.ne'⟩
  · intro a b q p ha hb h
    exact ⟨pos3 a b q p ha hb h, dotJ _, (lemA _ (pos3 a b q p ha hb h)).2⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [oscH]
      norm_num
    · simp only [oscH]
      norm_num
    · simp only [sqNorm2, dot2, oscGrad]
      norm_num
    · simp only [sqNorm2, dot2, oscGrad]
      norm_num
    · exact (lemA _ (pos3 1 4 2 0 (by norm_num) (by norm_num) (Or.inl (by norm_num)))).2
    · exact (lemA _ (pos3 1 4 0 1 (by norm_num) (by norm_num) (Or.inr (by norm_num)))).2

end OMA.MO140203

theorem OMA.solution : type_of% @OMA.S_mo_140203.main := by
  exact OMA.MO140203.main'
