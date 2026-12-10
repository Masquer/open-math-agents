import OMAStatements.S_mo_218908
import Mathlib

namespace OMA.MO218908

open OMA.S_mo_218908

open OMA.S_mo_218908

abbrev toCR {R : Type} (Rg : RingData R) (h : IsCommRing Rg) : CommRing R :=
  letI : Add R := ⟨Rg.add⟩
  letI : Mul R := ⟨Rg.mul⟩
  letI : Neg R := ⟨Rg.neg⟩
  letI : Zero R := ⟨Rg.zero⟩
  letI : One R := ⟨Rg.one⟩
  CommRing.ofMinimalAxioms h.1 h.2.1
    (fun x => (h.2.2.2.1 (Rg.neg x) x).trans (h.2.2.2.2.1 x))
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    (fun a b c => show Rg.mul a (Rg.add b c) = Rg.add (Rg.mul a b) (Rg.mul a c) by
      rw [h.2.2.2.2.2.2.2.2.1 a (Rg.add b c), h.2.2.2.2.2.2.2.2.2 b c a,
        h.2.2.2.2.2.2.2.2.1 b a, h.2.2.2.2.2.2.2.2.1 c a])

theorem main' : 
    ((∀ x y : Int,
        (fDual intRing (x, 1) (y, 0)).2 = -3 * (x * x) ∧
        (fDual intRing (x, 0) (y, 1)).2 = 2 * y) ∧
      (∀ x y : Int, (-3 * (x * x) = 0 ∧ 2 * y = 0) ↔ (x = 0 ∧ y = 0)) ∧
      (∀ t0 x y : Int, t0 ≠ 0 → fMap intRing x y = t0 →
        ¬ (-3 * (x * x) = 0 ∧ 2 * y = 0))) ∧
    ((∀ {R : Type} (Rg : RingData R),
        IsCommRing Rg → (∀ z : R, Rg.add (Rg.add z z) z = Rg.zero) →
        (∀ x y : R,
          (fDual Rg (x, Rg.one) (y, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = Rg.add y y) ∧
        (Rg.one ≠ Rg.zero → Rg.neg Rg.one ≠ Rg.zero) ∧
        (∀ a : R,
          fMap Rg (Rg.neg a) Rg.zero = Rg.mul a (Rg.mul a a) ∧
          (fDual Rg (Rg.neg a, Rg.one) (Rg.zero, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (Rg.neg a, Rg.zero) (Rg.zero, Rg.one)).2 = Rg.zero)) ∧
      (∀ h : Nat → Fin 3, cubeCoeff2F3 h = 0 ∧ cubeCoeff2F3 h ≠ 1)) ∧
    ((∀ {R : Type} (Rg : RingData R),
        IsCommRing Rg → (∀ z : R, Rg.add z z = Rg.zero) →
        (∀ x y : R,
          (fDual Rg (x, Rg.one) (y, Rg.zero)).2 = Rg.neg (Rg.mul x x) ∧
          (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = Rg.zero) ∧
        (∀ b : R,
          fMap Rg Rg.zero b = Rg.mul b b ∧
          (fDual Rg (Rg.zero, Rg.one) (b, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (Rg.zero, Rg.zero) (b, Rg.one)).2 = Rg.zero)) ∧
      (∀ h : Nat → Fin 2, sqCoeff3F2 h = 0 ∧ sqCoeff3F2 h ≠ 1))
    := by
  have k3 : ∀ a b c : Fin 3,
      a * a * c + (a * b + b * a) * b + (a * c + b * b + c * a) * a = 0 := by decide
  have k2 : ∀ a b c d : Fin 2, a * d + b * c + c * b + d * a = 0 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y
    constructor
    · simp only [fDual, dualAdd, dualMul, dualNeg, intRing]
      ring
    · simp only [fDual, dualAdd, dualMul, dualNeg, intRing]
      ring
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mul_self_eq_zero.mp (by linarith), by linarith⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · intro t0 x y ht hf hh
    obtain ⟨h1, h2⟩ := hh
    have hx : x = 0 := mul_self_eq_zero.mp (by linarith)
    have hy : y = 0 := by linarith
    subst hx
    subst hy
    exact ht (hf.symm.trans (by simp [fMap, intRing]))
  · intro R Rg h h3
    let inst : CommRing R := toCR Rg h
    have ea : ∀ x y : R, Rg.add x y = x + y := fun _ _ => rfl
    have em : ∀ x y : R, Rg.mul x y = x * y := fun _ _ => rfl
    have en : ∀ x : R, Rg.neg x = -x := fun _ => rfl
    have ez : Rg.zero = (0 : R) := rfl
    have eo : Rg.one = (1 : R) := rfl
    have h3' : ∀ z : R, z + z + z = 0 := h3
    refine ⟨fun x y => ⟨?_, ?_⟩, ?_, fun a => ⟨?_, ?_, ?_⟩⟩
    · simp only [fDual, dualAdd, dualMul, dualNeg, ea, em, en, ez, eo]
      linear_combination (-1 : R) * h3' (x * x)
    · simp only [fDual, dualAdd, dualMul, dualNeg, ea, em, en, ez, eo]
      ring
    · simp only [ez, eo, en]
      intro h1 h2
      exact h1 (by linear_combination (-1 : R) * h2)
    · simp only [fMap, ea, em, en, ez]
      ring
    · simp only [fDual, dualAdd, dualMul, dualNeg, ea, em, en, ez, eo]
      linear_combination (-1 : R) * h3' (a * a)
    · simp only [fDual, dualAdd, dualMul, dualNeg, ea, em, en, ez, eo]
      ring
  · intro h
    have h0 := k3 (h 0) (h 1) (h 2)
    exact ⟨h0, by rw [show cubeCoeff2F3 h = 0 from h0]; decide⟩
  · intro R Rg h h2
    let inst : CommRing R := toCR Rg h
    have ea : ∀ x y : R, Rg.add x y = x + y := fun _ _ => rfl
    have em : ∀ x y : R, Rg.mul x y = x * y := fun _ _ => rfl
    have en : ∀ x : R, Rg.neg x = -x := fun _ => rfl
    have ez : Rg.zero = (0 : R) := rfl
    have eo : Rg.one = (1 : R) := rfl
    have h2' : ∀ z : R, z + z = 0 := h2
    refine ⟨fun x y => ⟨?_, ?_⟩, fun b => ⟨?_, ?_, ?_⟩⟩
    · simp only [fDual, dualAdd, dualMul, dualNeg, ea, em, en, ez, eo]
      linear_combination (-1 : R) * h2' (x * x)
    · simp only [fDual, dualAdd, dualMul, dualNeg, ea, em, en, ez, eo]
      linear_combination h2' y
    · simp only [fMap, ea, em, en, ez]
      ring
    · simp only [fDual, dualAdd, dualMul, dualNeg, ea, em, en, ez, eo]
      ring
    · simp only [fDual, dualAdd, dualMul, dualNeg, ea, em, en, ez, eo]
      linear_combination h2' b
  · intro h
    have h0 := k2 (h 0) (h 1) (h 2) (h 3)
    exact ⟨h0, by rw [show sqCoeff3F2 h = 0 from h0]; decide⟩

end OMA.MO218908

theorem OMA.solution : type_of% @OMA.S_mo_218908.main := by
  exact OMA.MO218908.main'
