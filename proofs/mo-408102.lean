import OMAStatements.S_mo_408102
import Mathlib

namespace OMA.MO408102

open OMA.S_mo_408102

open OMA.S_mo_408102

theorem L1 (r d m : Int) :
    (0 ≤ 1 * d + 0 * m ∧ 0 ≤ r * d + (-1) * m) ↔
      ∃ p q : Int, 0 ≤ p ∧ 0 ≤ q ∧ d = p * 1 + q * 0 ∧ m = p * r + q * (-1) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨d, r * d - m, by linarith, by linarith, by ring, by ring⟩
  · rintro ⟨p, q, hp, hq, hd, hm⟩
    have e : r * d + (-1) * m = q := by
      rw [hm, hd]
      ring
    constructor
    · linarith
    · rw [e]
      exact hq

theorem pairBlow (n c : Int) : pair (antiCan n c) blowupRay = c - 1 := by
  simp only [pair, antiCan, blowupRay]
  ring

theorem pairSec (n c r : Int) : pair (antiCan n c) (secantRay r) = n + 1 - (c - 1) * r := by
  simp only [pair, antiCan, secantRay]
  ring

theorem tri1 (r : Int) :
    tripleInt r (nefBoundary r) (nefBoundary r) (nefBoundary r) = r * (r - 1) * (r - 1) := by
  simp only [tripleInt, nefBoundary]
  ring

theorem tri2 (r : Int) (D : DivClass) : tripleInt r (nefBoundary r) planeTransform D = 0 := by
  simp only [tripleInt, nefBoundary, planeTransform]
  ring

theorem tri3 (r : Int) : tripleInt r planeTransform planeTransform hyperplane = 1 - r := by
  simp only [tripleInt, planeTransform, hyperplane]
  ring

theorem main' : 
    ((∀ r : Int, ∀ C : CurveClass,
      (0 ≤ pair hyperplane C ∧ 0 ≤ pair (nefBoundary r) C) ↔
      ∃ p q : Int, 0 ≤ p ∧ 0 ≤ q ∧
        C.d = p * (secantRay r).d + q * blowupRay.d ∧
        C.m = p * (secantRay r).m + q * blowupRay.m) ∧
     (∀ n c : Int, 2 ≤ c → 0 < pair (antiCan n c) blowupRay) ∧
     (∀ n c r : Int, 0 < pair (antiCan n c) (secantRay r) ↔ (c - 1) * r < n + 1) ∧
     (∀ n c r : Int, n + 1 ≤ (c - 1) * r → pair (antiCan n c) (secantRay r) ≤ 0)) ∧
    ((∀ r : Int,
      tripleInt r (nefBoundary r) (nefBoundary r) (nefBoundary r) = r * (r - 1) * (r - 1)) ∧
     (∀ r : Int, ∀ D : DivClass,
      tripleInt r (nefBoundary r) planeTransform D = 0) ∧
     (∀ r : Int,
      tripleInt r planeTransform planeTransform hyperplane = 1 - r)) ∧
    ((0 < pair (antiCan 3 2) (secantRay 1) ∧
      tripleInt 1 (nefBoundary 1) (nefBoundary 1) (nefBoundary 1) = 0 ∧
      ∀ D : DivClass, tripleInt 1 (nefBoundary 1) (nefBoundary 1) D = 0) ∧
     (∀ r : Int, (r = 2 ∨ r = 3) →
      0 < pair (antiCan 3 2) (secantRay r) ∧
      0 < tripleInt r (nefBoundary r) (nefBoundary r) (nefBoundary r) ∧
      tripleInt r planeTransform planeTransform hyperplane < 0) ∧
     (∀ r : Int, 4 ≤ r →
      pair (antiCan 3 2) (secantRay r) ≤ 0 ∧
      (5 ≤ r → pair (antiCan 3 2) (secantRay r) < 0)))
    := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨tri1, tri2, tri3⟩, ⟨⟨by decide, by decide, ?_⟩, ?_, ?_⟩⟩
  · intro r C
    exact L1 r C.d C.m
  · intro n c h
    rw [pairBlow]
    linarith
  · intro n c r
    rw [pairSec]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · intro n c r h
    rw [pairSec]
    linarith
  · intro D
    simp only [tripleInt, nefBoundary]
    ring
  · rintro r (rfl | rfl)
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide⟩
  · intro r h
    rw [pairSec]
    exact ⟨by linarith, fun h5 => by linarith⟩

end OMA.MO408102

theorem OMA.solution : type_of% @OMA.S_mo_408102.main := by
  exact OMA.MO408102.main'
