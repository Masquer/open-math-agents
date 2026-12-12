import OMAStatements.S_mo_22999
import Mathlib

namespace OMA.MO22999

open OMA.S_mo_22999

open OMA.S_mo_22999

theorem p1 (m : Nat) (W : Type) (zeroW : W) (pull : (Fin m → Rat) → W) (e ω : Fin m → Rat)
    (h : ∀ u : Fin m → Rat, pull u = zeroW ↔ ∃ c : Rat, ∀ i, u i = c * e i) :
    (pull ω = zeroW ↔ ∃ c : Rat, ∀ i, ω i = c * e i) ∧
    ((∃ i, ω i ≠ 0) → ∀ c : Rat, (∀ i, ω i = c * e i) → c ≠ 0) := by
  refine ⟨h ω, ?_⟩
  rintro ⟨i, hi⟩ c hc hc0
  apply hi
  rw [hc i, hc0, zero_mul]

theorem p2 (c w : Rat) (hw : w ≠ 0) : (c * w ≠ 0 ↔ c ≠ 0) ∧ (c + (-c)) * w = 0 := by
  refine ⟨⟨?_, ?_⟩, by ring⟩
  · intro h hc
    apply h
    rw [hc, zero_mul]
  · intro hc
    exact mul_ne_zero hc hw

theorem p3 (p : Vec4) (h : onS3 p) :
    isTangentS3 p (hopfReeb p) ∧
    isTangentS3 p (hopfHoriz1 p) ∧
    isTangentS3 p (hopfHoriz2 p) ∧
    hopfAlpha p (hopfReeb p) = 1 ∧
    hopfAlpha p (hopfHoriz1 p) = 0 ∧
    hopfAlpha p (hopfHoriz2 p) = 0 ∧
    (∀ v : Vec4, isTangentS3 p v → hopfDAlpha (hopfReeb p) v = 0) ∧
    hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p) = 2 ∧
    ∀ c : Rat,
      (c * hopfAlpha p (hopfReeb p)) * (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) =
        2 * (c * c) ∧
      ((c * hopfAlpha p (hopfReeb p)) * (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) ≠ 0 ↔
        c ≠ 0) := by
  have h' : p.x1 * p.x1 + p.y1 * p.y1 + p.x2 * p.x2 + p.y2 * p.y2 = 1 := h
  have hA : hopfAlpha p (hopfReeb p) = 1 := by
    simp only [hopfAlpha, hopfReeb]
    linear_combination h'
  have hD : hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p) = 2 := by
    simp only [hopfDAlpha, hopfHoriz1, hopfHoriz2]
    linear_combination 2 * h'
  refine ⟨?_, ?_, ?_, hA, ?_, ?_, ?_, hD, ?_⟩
  · simp only [isTangentS3, dot4, hopfReeb]
    ring
  · simp only [isTangentS3, dot4, hopfHoriz1]
    ring
  · simp only [isTangentS3, dot4, hopfHoriz2]
    ring
  · simp only [hopfAlpha, hopfHoriz1]
    ring
  · simp only [hopfAlpha, hopfHoriz2]
    ring
  · intro v hv
    have hv' : p.x1 * v.x1 + p.y1 * v.y1 + p.x2 * v.x2 + p.y2 * v.y2 = 0 := hv
    simp only [hopfDAlpha, hopfReeb]
    linear_combination (-2 : Rat) * hv'
  · intro c
    rw [hA, hD]
    have e : c * 1 * (c * 2) = 2 * (c * c) := by ring
    refine ⟨e, ⟨?_, ?_⟩⟩
    · intro hne hc
      apply hne
      subst hc
      ring
    · intro hc
      rw [e]
      exact mul_ne_zero two_ne_zero (mul_ne_zero hc hc)

theorem main' : 
    (∀ (m : Nat) (W : Type) (zeroW : W) (pull : (Fin m → Rat) → W) (e ω : Fin m → Rat),
      (∀ u : Fin m → Rat, pull u = zeroW ↔ ∃ c : Rat, ∀ i, u i = c * e i) →
      (pull ω = zeroW ↔ ∃ c : Rat, ∀ i, ω i = c * e i) ∧
      ((∃ i, ω i ≠ 0) → ∀ c : Rat, (∀ i, ω i = c * e i) → c ≠ 0)) ∧
    (∀ c ωTop : Rat, ωTop ≠ 0 →
      (c * ωTop ≠ 0 ↔ c ≠ 0) ∧
      (c + (-c)) * ωTop = 0) ∧
    (∀ p : Vec4, onS3 p →
      isTangentS3 p (hopfReeb p) ∧
      isTangentS3 p (hopfHoriz1 p) ∧
      isTangentS3 p (hopfHoriz2 p) ∧
      hopfAlpha p (hopfReeb p) = 1 ∧
      hopfAlpha p (hopfHoriz1 p) = 0 ∧
      hopfAlpha p (hopfHoriz2 p) = 0 ∧
      (∀ v : Vec4, isTangentS3 p v → hopfDAlpha (hopfReeb p) v = 0) ∧
      hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p) = 2 ∧
      ∀ c : Rat,
        (c * hopfAlpha p (hopfReeb p)) * (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) =
          2 * (c * c) ∧
        ((c * hopfAlpha p (hopfReeb p)) * (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) ≠ 0 ↔
          c ≠ 0))
    := by
  exact ⟨p1, p2, p3⟩

end OMA.MO22999

theorem OMA.solution : type_of% @OMA.S_mo_22999.main := by
  exact OMA.MO22999.main'
