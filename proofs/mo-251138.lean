import OMAStatements.S_mo_251138
import Mathlib

namespace OMA.MO251138

open OMA.S_mo_251138

open OMA.S_mo_251138

theorem q1 (u v : Int) : tauPlane u v = (u, v) ↔ u = 0 ∧ v = 0 := by
  show (-u, -v) = (u, v) ↔ u = 0 ∧ v = 0
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

theorem q2 (u v : Int) :
    a1Quot (-u) (-v) = a1Quot u v ∧
      (a1Quot u v).1 * (a1Quot u v).2.2 - (a1Quot u v).2.1 * (a1Quot u v).2.1 = 0 := by
  constructor
  · show (-u * -u, -u * -v, -v * -v) = (u * u, u * v, v * v)
    rw [neg_mul_neg, neg_mul_neg, neg_mul_neg]
  · show u * u * (v * v) - u * v * (u * v) = 0
    ring

theorem q3 (u s : Int) :
    blowupChart1 (tauChart1 u s).1 (tauChart1 u s).2 =
        tauPlane (blowupChart1 u s).1 (blowupChart1 u s).2 ∧
      (tauChart1 u s = (u, s) ↔ u = 0) ∧
      smoothQuot1 (tauChart1 u s).1 (tauChart1 u s).2 = smoothQuot1 u s := by
  refine ⟨?_, ?_, ?_⟩
  · show (-u, -u * s) = (-u, -(u * s))
    rw [neg_mul]
  · show (-u, s) = (u, s) ↔ u = 0
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h, _⟩
      omega
    · intro h
      exact ⟨by omega, rfl⟩
  · show (-u * -u, s) = (u * u, s)
    rw [neg_mul_neg]

theorem q4 (r v : Int) :
    blowupChart2 (tauChart2 r v).1 (tauChart2 r v).2 =
        tauPlane (blowupChart2 r v).1 (blowupChart2 r v).2 ∧
      (tauChart2 r v = (r, v) ↔ v = 0) ∧
      smoothQuot2 (tauChart2 r v).1 (tauChart2 r v).2 = smoothQuot2 r v := by
  refine ⟨?_, ?_, ?_⟩
  · show (r * -v, -v) = (-(r * v), -v)
    rw [mul_neg]
  · show (r, -v) = (r, v) ↔ v = 0
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨_, h⟩
      omega
    · intro h
      exact ⟨rfl, by omega⟩
  · show (r, -v * -v) = (r, v * v)
    rw [neg_mul_neg]

theorem sq4 (a b0 b1 b2 b3 P : Int)
    (hP : P = (-2) * a * a + a * (b0 + b1 + b2 + b3) + a * (b0 + b1 + b2 + b3) -
      2 * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3)) :
    (∃ q : Int, P = 2 * q) ∧ P ≤ 0 ∧ P ≠ -1 ∧
      (P = 0 ↔ a = 2 * b0 ∧ b1 = b0 ∧ b2 = b0 ∧ b3 = b0) := by
  have key : 2 * P = -((a - 2 * b0) * (a - 2 * b0) + (a - 2 * b1) * (a - 2 * b1) +
      (a - 2 * b2) * (a - 2 * b2) + (a - 2 * b3) * (a - 2 * b3)) := by
    rw [hP]
    ring
  have n0 := mul_self_nonneg (a - 2 * b0)
  have n1 := mul_self_nonneg (a - 2 * b1)
  have n2 := mul_self_nonneg (a - 2 * b2)
  have n3 := mul_self_nonneg (a - 2 * b3)
  have hev : P = 2 * (-(a * a) + a * (b0 + b1 + b2 + b3) -
      (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3)) := by
    rw [hP]
    ring
  have hq : ∃ q : Int, P = 2 * q := ⟨_, hev⟩
  refine ⟨hq, by linarith, ?_, ?_⟩
  · intro h
    obtain ⟨q, hq'⟩ := hq
    omega
  · constructor
    · intro h
      have z0 : (a - 2 * b0) * (a - 2 * b0) = 0 := by linarith
      have z1 : (a - 2 * b1) * (a - 2 * b1) = 0 := by linarith
      have z2 : (a - 2 * b2) * (a - 2 * b2) = 0 := by linarith
      have z3 : (a - 2 * b3) * (a - 2 * b3) = 0 := by linarith
      have e0 := mul_self_eq_zero.mp z0
      have e1 := mul_self_eq_zero.mp z1
      have e2 := mul_self_eq_zero.mp z2
      have e3 := mul_self_eq_zero.mp z3
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨h0, h1, h2, h3⟩
      have d0 : a - 2 * b0 = 0 := by omega
      have d1 : a - 2 * b1 = 0 := by omega
      have d2 : a - 2 * b2 = 0 := by omega
      have d3 : a - 2 * b3 = 0 := by omega
      rw [d0, d1, d2, d3] at key
      omega

theorem q5 (D : FiberDivX) :
    (∃ q : Int, pairX D D = 2 * q) ∧ pairX D D ≤ 0 ∧ pairX D D ≠ -1 ∧
      (pairX D D = 0 ↔ D.a = 2 * D.b 0 ∧ D.b 1 = D.b 0 ∧ D.b 2 = D.b 0 ∧ D.b 3 = D.b 0) ∧
      pairX fiberX D = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sq4 D.a (D.b 0) (D.b 1) (D.b 2) (D.b 3) (pairX D D) rfl
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp only [pairX, fiberX]
  ring

theorem q6 (D1 D2 : FiberDivX) : pairY (pullDiv D1) (pullDiv D2) = 2 * pairX D1 D2 := by
  simp only [pairY, pullDiv, pairX]
  ring

theorem q7 (D : FiberDivY) : pairY fiberY D = 0 := by
  simp only [pairY, fiberY]
  ring

theorem main' : 
    ((∀ u v : Int, tauPlane u v = (u, v) ↔ u = 0 ∧ v = 0) ∧
     (∀ u v : Int,
       let q := a1Quot u v
       a1Quot (-u) (-v) = q ∧ q.1 * q.2.2 - q.2.1 * q.2.1 = 0)) ∧
    ((∀ u s : Int,
       blowupChart1 (tauChart1 u s).1 (tauChart1 u s).2 = tauPlane (blowupChart1 u s).1 (blowupChart1 u s).2 ∧
       (tauChart1 u s = (u, s) ↔ u = 0) ∧
       smoothQuot1 (tauChart1 u s).1 (tauChart1 u s).2 = smoothQuot1 u s) ∧
     (∀ r v : Int,
       blowupChart2 (tauChart2 r v).1 (tauChart2 r v).2 = tauPlane (blowupChart2 r v).1 (blowupChart2 r v).2 ∧
       (tauChart2 r v = (r, v) ↔ v = 0) ∧
       smoothQuot2 (tauChart2 r v).1 (tauChart2 r v).2 = smoothQuot2 r v)) ∧
    ((∀ D : FiberDivX,
       (∃ q : Int, pairX D D = 2 * q) ∧
       pairX D D ≤ 0 ∧
       pairX D D ≠ -1 ∧
       (pairX D D = 0 ↔ D.a = 2 * D.b 0 ∧ D.b 1 = D.b 0 ∧ D.b 2 = D.b 0 ∧ D.b 3 = D.b 0) ∧
       pairX fiberX D = 0) ∧
     (∀ i : Fin 4, pairX (outerX i) (outerX i) = -2)) ∧
    ((∀ D1 D2 : FiberDivX, pairY (pullDiv D1) (pullDiv D2) = 2 * pairX D1 D2) ∧
     (∀ D : FiberDivY, pairY fiberY D = 0) ∧
     (∀ i : Fin 4, pairY (excY i) (excY i) = -1) ∧
     (∀ i j : Fin 4, i ≠ j → pairY (excY i) (excY j) = 0))
    := by
  refine ⟨⟨q1, ?_⟩, ⟨q3, q4⟩, ⟨q5, by decide⟩, ⟨q6, q7, by decide, by decide⟩⟩
  intro u v
  exact q2 u v

end OMA.MO251138

theorem OMA.solution : type_of% @OMA.S_mo_251138.main := by
  exact OMA.MO251138.main'
