import OMAStatements.S_mo_237703
import Mathlib

namespace OMA.MO237703

open OMA.S_mo_237703

open OMA.S_mo_237703

theorem main' : 
    (∀ (p φ₁ φ₂ : Nat → Int),
        p 0 = 1 → IsFpsInverse p φ₁ → IsFpsInverse p φ₂ → ∀ n : Nat, φ₁ n = φ₂ n) ∧
    (∀ y : Int,
        (∀ i j : Nat, fglChiY y i j = fglChiY y j i) ∧
        (∀ i : Nat, fglChiY y i 0 = if i = 1 then 1 else 0) ∧
        (∀ x z w : Int,
            chiYAssocNumL y x z w = chiYAssocNumR y x z w ∧
            chiYAssocDenL y x z w = chiYAssocDenR y x z w)) ∧
    IsFpsInverse (fglPartial2 fglAdd) fpsOne ∧
    (∀ β : Int, IsFpsInverse (fglPartial2 (fglMul β)) (intPow β)) ∧
    (∀ y : Int, IsFpsInverse (fglPartial2 (fglChiY y)) (chiYProj y)) ∧
    ((∀ i j : Nat, fglChiY 0 i j = fglMul 1 i j) ∧ (∀ n : Nat, chiYProj 0 n = 1)) ∧
    (∀ n : Nat, chiYProj 1 n = if n % 2 = 0 then 1 else 0) ∧
    (∀ n : Nat, chiYProj (-1) n = (n + 1 : Int))
    := by
  have SH : ∀ (n : Nat) (f : Nat → Int),
      OMA.S_mo_237703.natSumInt (n + 1) f = f 0 + OMA.S_mo_237703.natSumInt n (fun k => f (k + 1)) := by
    intro n f
    induction n with
    | zero =>
      show (0 : Int) + f 0 = f 0 + 0
      ring
    | succ n ih =>
      show OMA.S_mo_237703.natSumInt (n + 1) f + f (n + 1)
          = f 0 + (OMA.S_mo_237703.natSumInt n (fun k => f (k + 1)) + f (n + 1))
      rw [ih]
      ring
  have Z : ∀ (n : Nat) (f : Nat → Int), (∀ k, k < n → f k = 0) → OMA.S_mo_237703.natSumInt n f = 0 := by
    intro n f
    induction n with
    | zero =>
      intro _
      rfl
    | succ n ih =>
      intro h
      show OMA.S_mo_237703.natSumInt n f + f n = 0
      linarith [ih (fun k hk => h k (by omega)), h n (by omega)]
  have CG : ∀ (n : Nat) (f g : Nat → Int), (∀ k, k < n → f k = g k) →
      OMA.S_mo_237703.natSumInt n f = OMA.S_mo_237703.natSumInt n g := by
    intro n f g
    induction n with
    | zero =>
      intro _
      rfl
    | succ n ih =>
      intro h
      show OMA.S_mo_237703.natSumInt n f + f n = OMA.S_mo_237703.natSumInt n g + g n
      rw [ih (fun k hk => h k (by omega)), h n (by omega)]
  have o0 : OMA.S_mo_237703.fpsOne 0 = 1 := by
    show (if (0 : Nat) = 0 then (1 : Int) else 0) = 1
    exact if_pos rfl
  have oS : ∀ m : Nat, OMA.S_mo_237703.fpsOne (m + 1) = 0 := by
    intro m
    show (if m + 1 = 0 then (1 : Int) else 0) = 0
    exact if_neg (by omega)
  have H1 : ∀ (p φ₁ φ₂ : Nat → Int), p 0 = 1 → OMA.S_mo_237703.IsFpsInverse p φ₁ → OMA.S_mo_237703.IsFpsInverse p φ₂ →
      ∀ n : Nat, φ₁ n = φ₂ n := by
    intro p φ₁ φ₂ hp a b n
    refine Nat.strong_induction_on n ?_
    intro n ih
    have a1 : OMA.S_mo_237703.natSumInt (n + 1) (fun k => p k * φ₁ (n - k)) = OMA.S_mo_237703.fpsOne n := a n
    have b1 : OMA.S_mo_237703.natSumInt (n + 1) (fun k => p k * φ₂ (n - k)) = OMA.S_mo_237703.fpsOne n := b n
    have e1 : OMA.S_mo_237703.natSumInt (n + 1) (fun k => p k * φ₁ (n - k))
        = p 0 * φ₁ n + OMA.S_mo_237703.natSumInt n (fun k => p (k + 1) * φ₁ (n - (k + 1))) := SH n _
    have e2 : OMA.S_mo_237703.natSumInt (n + 1) (fun k => p k * φ₂ (n - k))
        = p 0 * φ₂ n + OMA.S_mo_237703.natSumInt n (fun k => p (k + 1) * φ₂ (n - (k + 1))) := SH n _
    have e3 : OMA.S_mo_237703.natSumInt n (fun k => p (k + 1) * φ₁ (n - (k + 1)))
        = OMA.S_mo_237703.natSumInt n (fun k => p (k + 1) * φ₂ (n - (k + 1))) :=
      CG n _ _ (fun k hk => by
        show p (k + 1) * φ₁ (n - (k + 1)) = p (k + 1) * φ₂ (n - (k + 1))
        rw [ih (n - (k + 1)) (by omega)])
    rw [hp] at e1 e2
    linarith
  have H2 : ∀ y : Int,
      (∀ i j : Nat, OMA.S_mo_237703.fglChiY y i j = OMA.S_mo_237703.fglChiY y j i) ∧
      (∀ i : Nat, OMA.S_mo_237703.fglChiY y i 0 = if i = 1 then 1 else 0) ∧
      (∀ x z w : Int, OMA.S_mo_237703.chiYAssocNumL y x z w = OMA.S_mo_237703.chiYAssocNumR y x z w ∧
        OMA.S_mo_237703.chiYAssocDenL y x z w = OMA.S_mo_237703.chiYAssocDenR y x z w) := by
    intro y
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      show (if i = j + 1 then OMA.S_mo_237703.intPow (-y) (j) else if j = i + 1 then OMA.S_mo_237703.intPow (-y) (i) else if i = j ∧ i ≥ 1 then (y - 1) * OMA.S_mo_237703.intPow (-y) (i - 1) else 0)
          = (if j = i + 1 then OMA.S_mo_237703.intPow (-y) (i) else if i = j + 1 then OMA.S_mo_237703.intPow (-y) (j) else if j = i ∧ j ≥ 1 then (y - 1) * OMA.S_mo_237703.intPow (-y) (j - 1) else 0)
      by_cases c1 : i = j + 1
      · rw [if_pos c1, if_neg (by omega : ¬ j = i + 1), if_pos c1]
      · by_cases c2 : j = i + 1
        · rw [if_neg c1, if_pos c2, if_pos c2]
        · by_cases c3 : i = j ∧ i ≥ 1
          · rw [if_neg c1, if_neg c2, if_pos c3, if_neg c2, if_neg c1,
              if_pos (by omega : j = i ∧ j ≥ 1), c3.1]
          · rw [if_neg c1, if_neg c2, if_neg c3, if_neg c2, if_neg c1,
              if_neg (by omega : ¬ (j = i ∧ j ≥ 1))]
    · intro i
      show (if i = (0 : Nat) + 1 then OMA.S_mo_237703.intPow (-y) ((0 : Nat)) else if (0 : Nat) = i + 1 then OMA.S_mo_237703.intPow (-y) (i) else if i = (0 : Nat) ∧ i ≥ 1 then (y - 1) * OMA.S_mo_237703.intPow (-y) (i - 1) else 0) = (if i = 1 then (1 : Int) else 0)
      by_cases c : i = 1
      · rw [if_pos (by omega : i = (0 : Nat) + 1)]
        exact (if_pos c).symm
      · rw [if_neg (by omega : ¬ i = (0 : Nat) + 1), if_neg (by omega : ¬ (0 : Nat) = i + 1),
          if_neg (by omega : ¬ (i = (0 : Nat) ∧ i ≥ 1))]
        exact (if_neg c).symm
    · intro x z w
      refine ⟨?_, ?_⟩
      · show (x + z + (y - 1) * x * z) + w * (1 + y * x * z) + (y - 1) * (x + z + (y - 1) * x * z) * w
            = x * (1 + y * z * w) + (z + w + (y - 1) * z * w) + (y - 1) * x * (z + w + (y - 1) * z * w)
        ring
      · show (1 + y * x * z) + y * (x + z + (y - 1) * x * z) * w
            = (1 + y * z * w) + y * x * (z + w + (y - 1) * z * w)
        ring
  have H3 : OMA.S_mo_237703.IsFpsInverse (OMA.S_mo_237703.fglPartial2 OMA.S_mo_237703.fglAdd) OMA.S_mo_237703.fpsOne := by
    intro n
    have hA0 : OMA.S_mo_237703.fglAdd 0 1 = 1 := by
      show (if ((0 : Nat) = 1 ∧ (1 : Nat) = 0) ∨ ((0 : Nat) = 0 ∧ (1 : Nat) = 1) then (1 : Int) else 0) = 1
      exact if_pos (by decide)
    have hA1 : ∀ k : Nat, OMA.S_mo_237703.fglAdd (k + 1) 1 = 0 := by
      intro k
      show (if (k + 1 = 1 ∧ (1 : Nat) = 0) ∨ (k + 1 = 0 ∧ (1 : Nat) = 1) then (1 : Int) else 0) = 0
      exact if_neg (by omega)
    have e1 : OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.fglAdd k 1 * OMA.S_mo_237703.fpsOne (n - k))
        = OMA.S_mo_237703.fglAdd 0 1 * OMA.S_mo_237703.fpsOne n
          + OMA.S_mo_237703.natSumInt n (fun k => OMA.S_mo_237703.fglAdd (k + 1) 1 * OMA.S_mo_237703.fpsOne (n - (k + 1))) := SH n _
    have e2 : OMA.S_mo_237703.natSumInt n (fun k => OMA.S_mo_237703.fglAdd (k + 1) 1 * OMA.S_mo_237703.fpsOne (n - (k + 1))) = 0 :=
      Z n _ (fun k _ => by
        show OMA.S_mo_237703.fglAdd (k + 1) 1 * OMA.S_mo_237703.fpsOne (n - (k + 1)) = 0
        rw [hA1 k, zero_mul])
    show OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.fglAdd k 1 * OMA.S_mo_237703.fpsOne (n - k)) = OMA.S_mo_237703.fpsOne n
    rw [e1, e2, hA0]
    ring
  have H4 : ∀ β : Int, OMA.S_mo_237703.IsFpsInverse (OMA.S_mo_237703.fglPartial2 (OMA.S_mo_237703.fglMul β)) (OMA.S_mo_237703.intPow β) := by
    intro β n
    have hA0 : OMA.S_mo_237703.fglMul β 0 1 = 1 := by
      show (if ((0 : Nat) = 1 ∧ (1 : Nat) = 0) ∨ ((0 : Nat) = 0 ∧ (1 : Nat) = 1) then (1 : Int) else if (0 : Nat) = 1 ∧ (1 : Nat) = 1 then -β else 0) = 1
      exact if_pos (by decide)
    have hA1 : OMA.S_mo_237703.fglMul β 1 1 = -β := by
      show (if ((1 : Nat) = 1 ∧ (1 : Nat) = 0) ∨ ((1 : Nat) = 0 ∧ (1 : Nat) = 1) then (1 : Int) else if (1 : Nat) = 1 ∧ (1 : Nat) = 1 then -β else 0) = -β
      rw [if_neg (by decide : ¬ (((1 : Nat) = 1 ∧ (1 : Nat) = 0) ∨ ((1 : Nat) = 0 ∧ (1 : Nat) = 1))), if_pos (by decide : ((1 : Nat) = 1 ∧ (1 : Nat) = 1))]
    have hA2 : ∀ k : Nat, OMA.S_mo_237703.fglMul β (k + 1 + 1) 1 = 0 := by
      intro k
      show (if (k + 1 + 1 = 1 ∧ (1 : Nat) = 0) ∨ (k + 1 + 1 = 0 ∧ (1 : Nat) = 1) then (1 : Int) else if k + 1 + 1 = 1 ∧ (1 : Nat) = 1 then -β else 0) = 0
      rw [if_neg (by omega : ¬ ((k + 1 + 1 = 1 ∧ (1 : Nat) = 0) ∨ (k + 1 + 1 = 0 ∧ (1 : Nat) = 1))), if_neg (by omega : ¬ (k + 1 + 1 = 1 ∧ (1 : Nat) = 1))]
    cases n with
    | zero =>
      have e1 : OMA.S_mo_237703.natSumInt (0 + 1) (fun k => OMA.S_mo_237703.fglMul β k 1 * OMA.S_mo_237703.intPow β (0 - k))
          = 0 + OMA.S_mo_237703.fglMul β 0 1 * 1 := rfl
      show OMA.S_mo_237703.natSumInt (0 + 1) (fun k => OMA.S_mo_237703.fglMul β k 1 * OMA.S_mo_237703.intPow β (0 - k)) = OMA.S_mo_237703.fpsOne 0
      rw [e1, hA0]
      exact (by norm_num : (0 : Int) + 1 * 1 = 1).trans o0.symm
    | succ m =>
      have e1 : OMA.S_mo_237703.natSumInt (m + 1 + 1) (fun k => OMA.S_mo_237703.fglMul β k 1 * OMA.S_mo_237703.intPow β (m + 1 - k))
          = OMA.S_mo_237703.fglMul β 0 1 * OMA.S_mo_237703.intPow β (m + 1)
            + OMA.S_mo_237703.natSumInt (m + 1) (fun k => OMA.S_mo_237703.fglMul β (k + 1) 1 * OMA.S_mo_237703.intPow β (m + 1 - (k + 1))) :=
        SH (m + 1) _
      have e2 : OMA.S_mo_237703.natSumInt (m + 1) (fun k => OMA.S_mo_237703.fglMul β (k + 1) 1 * OMA.S_mo_237703.intPow β (m + 1 - (k + 1)))
          = OMA.S_mo_237703.fglMul β 1 1 * OMA.S_mo_237703.intPow β m
            + OMA.S_mo_237703.natSumInt m (fun k => OMA.S_mo_237703.fglMul β (k + 1 + 1) 1 * OMA.S_mo_237703.intPow β (m + 1 - (k + 1 + 1))) :=
        SH m _
      have e3 : OMA.S_mo_237703.natSumInt m (fun k => OMA.S_mo_237703.fglMul β (k + 1 + 1) 1 * OMA.S_mo_237703.intPow β (m + 1 - (k + 1 + 1))) = 0 :=
        Z m _ (fun k _ => by
          show OMA.S_mo_237703.fglMul β (k + 1 + 1) 1 * OMA.S_mo_237703.intPow β (m + 1 - (k + 1 + 1)) = 0
          rw [hA2 k, zero_mul])
      show OMA.S_mo_237703.natSumInt (m + 1 + 1) (fun k => OMA.S_mo_237703.fglMul β k 1 * OMA.S_mo_237703.intPow β (m + 1 - k)) = OMA.S_mo_237703.fpsOne (m + 1)
      rw [e1, e2, e3, hA0, hA1, oS m]
      show 1 * (β * OMA.S_mo_237703.intPow β m) + (-β * OMA.S_mo_237703.intPow β m + 0) = 0
      ring
  have H5 : ∀ y : Int, OMA.S_mo_237703.IsFpsInverse (OMA.S_mo_237703.fglPartial2 (OMA.S_mo_237703.fglChiY y)) (OMA.S_mo_237703.chiYProj y) := by
    intro y n
    have hB0 : OMA.S_mo_237703.fglChiY y 0 1 = OMA.S_mo_237703.intPow (-y) 0 := by
      show (if (0 : Nat) = (1 : Nat) + 1 then OMA.S_mo_237703.intPow (-y) ((1 : Nat)) else if (1 : Nat) = (0 : Nat) + 1 then OMA.S_mo_237703.intPow (-y) ((0 : Nat)) else if (0 : Nat) = (1 : Nat) ∧ (0 : Nat) ≥ 1 then (y - 1) * OMA.S_mo_237703.intPow (-y) ((0 : Nat) - 1) else 0) = OMA.S_mo_237703.intPow (-y) 0
      rw [if_neg (by decide : ¬ (0 : Nat) = (1 : Nat) + 1), if_pos (by decide : (1 : Nat) = (0 : Nat) + 1)]
    have hB1 : OMA.S_mo_237703.fglChiY y 1 1 = (y - 1) * OMA.S_mo_237703.intPow (-y) ((1 : Nat) - 1) := by
      show (if (1 : Nat) = (1 : Nat) + 1 then OMA.S_mo_237703.intPow (-y) ((1 : Nat)) else if (1 : Nat) = (1 : Nat) + 1 then OMA.S_mo_237703.intPow (-y) ((1 : Nat)) else if (1 : Nat) = (1 : Nat) ∧ (1 : Nat) ≥ 1 then (y - 1) * OMA.S_mo_237703.intPow (-y) ((1 : Nat) - 1) else 0) = (y - 1) * OMA.S_mo_237703.intPow (-y) ((1 : Nat) - 1)
      rw [if_neg (by decide : ¬ (1 : Nat) = (1 : Nat) + 1), if_neg (by decide : ¬ (1 : Nat) = (1 : Nat) + 1),
        if_pos (by decide : (1 : Nat) = (1 : Nat) ∧ (1 : Nat) ≥ 1)]
    have hB2 : OMA.S_mo_237703.fglChiY y 2 1 = OMA.S_mo_237703.intPow (-y) 1 := by
      show (if (2 : Nat) = (1 : Nat) + 1 then OMA.S_mo_237703.intPow (-y) ((1 : Nat)) else if (1 : Nat) = (2 : Nat) + 1 then OMA.S_mo_237703.intPow (-y) ((2 : Nat)) else if (2 : Nat) = (1 : Nat) ∧ (2 : Nat) ≥ 1 then (y - 1) * OMA.S_mo_237703.intPow (-y) ((2 : Nat) - 1) else 0) = OMA.S_mo_237703.intPow (-y) 1
      exact if_pos (by decide)
    have hB3 : ∀ k : Nat, OMA.S_mo_237703.fglChiY y (k + 1 + 1 + 1) 1 = 0 := by
      intro k
      show (if (k + 1 + 1 + 1) = (1 : Nat) + 1 then OMA.S_mo_237703.intPow (-y) ((1 : Nat)) else if (1 : Nat) = (k + 1 + 1 + 1) + 1 then OMA.S_mo_237703.intPow (-y) ((k + 1 + 1 + 1)) else if (k + 1 + 1 + 1) = (1 : Nat) ∧ (k + 1 + 1 + 1) ≥ 1 then (y - 1) * OMA.S_mo_237703.intPow (-y) ((k + 1 + 1 + 1) - 1) else 0) = 0
      rw [if_neg (by omega : ¬ (k + 1 + 1 + 1) = (1 : Nat) + 1), if_neg (by omega : ¬ (1 : Nat) = (k + 1 + 1 + 1) + 1),
        if_neg (by omega : ¬ ((k + 1 + 1 + 1) = (1 : Nat) ∧ (k + 1 + 1 + 1) ≥ 1))]
    have I0 : OMA.S_mo_237703.intPow (-y) 0 = 1 := rfl
    have I1 : OMA.S_mo_237703.intPow (-y) 1 = -y := by
      show -y * (1 : Int) = -y
      ring
    have I11 : OMA.S_mo_237703.intPow (-y) ((1 : Nat) - 1) = 1 := rfl
    have hA0 : OMA.S_mo_237703.fglChiY y 0 1 = 1 := hB0.trans I0
    have hA1 : OMA.S_mo_237703.fglChiY y 1 1 = y - 1 := by
      rw [hB1, I11]
      ring
    have hA2 : OMA.S_mo_237703.fglChiY y 2 1 = -y := hB2.trans I1
    have cz : OMA.S_mo_237703.chiYProj y 0 = 1 := by
      show (0 : Int) + 1 = 1
      norm_num
    have c1 : OMA.S_mo_237703.chiYProj y 1 = 1 + -y := by
      show (0 : Int) + 1 + -y * 1 = 1 + -y
      ring
    have cs : ∀ m : Nat, OMA.S_mo_237703.chiYProj y (m + 1) = OMA.S_mo_237703.chiYProj y m + OMA.S_mo_237703.intPow (-y) (m + 1) := fun _ => rfl
    have ps : ∀ m : Nat, OMA.S_mo_237703.intPow (-y) (m + 1) = -y * OMA.S_mo_237703.intPow (-y) m := fun _ => rfl
    cases n with
    | zero =>
      have e1 : OMA.S_mo_237703.natSumInt (0 + 1) (fun k => OMA.S_mo_237703.fglChiY y k 1 * OMA.S_mo_237703.chiYProj y (0 - k)) = 0 + OMA.S_mo_237703.fglChiY y 0 1 * OMA.S_mo_237703.chiYProj y 0 := rfl
      show OMA.S_mo_237703.natSumInt (0 + 1) (fun k => OMA.S_mo_237703.fglChiY y k 1 * OMA.S_mo_237703.chiYProj y (0 - k)) = OMA.S_mo_237703.fpsOne 0
      rw [e1, hA0, cz]
      exact (by norm_num : (0 : Int) + 1 * 1 = 1).trans o0.symm
    | succ m =>
      cases m with
      | zero =>
        have e1 : OMA.S_mo_237703.natSumInt (1 + 1) (fun k => OMA.S_mo_237703.fglChiY y k 1 * OMA.S_mo_237703.chiYProj y (1 - k))
            = OMA.S_mo_237703.fglChiY y 0 1 * OMA.S_mo_237703.chiYProj y 1 + OMA.S_mo_237703.natSumInt 1 (fun k => OMA.S_mo_237703.fglChiY y (k + 1) 1 * OMA.S_mo_237703.chiYProj y (1 - (k + 1))) := SH 1 _
        have e2 : OMA.S_mo_237703.natSumInt 1 (fun k => OMA.S_mo_237703.fglChiY y (k + 1) 1 * OMA.S_mo_237703.chiYProj y (1 - (k + 1))) = 0 + OMA.S_mo_237703.fglChiY y 1 1 * OMA.S_mo_237703.chiYProj y 0 := rfl
        show OMA.S_mo_237703.natSumInt (1 + 1) (fun k => OMA.S_mo_237703.fglChiY y k 1 * OMA.S_mo_237703.chiYProj y (1 - k)) = OMA.S_mo_237703.fpsOne (0 + 1)
        rw [e1, e2, hA0, hA1, c1, cz, oS 0]
        ring
      | succ m =>
        have e1 : OMA.S_mo_237703.natSumInt (m + 1 + 1 + 1) (fun k => OMA.S_mo_237703.fglChiY y k 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - k))
            = OMA.S_mo_237703.fglChiY y 0 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1)
              + OMA.S_mo_237703.natSumInt (m + 1 + 1) (fun k => OMA.S_mo_237703.fglChiY y (k + 1) 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - (k + 1))) :=
          SH (m + 1 + 1) _
        have e2 : OMA.S_mo_237703.natSumInt (m + 1 + 1) (fun k => OMA.S_mo_237703.fglChiY y (k + 1) 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - (k + 1)))
            = OMA.S_mo_237703.fglChiY y 1 1 * OMA.S_mo_237703.chiYProj y (m + 1)
              + OMA.S_mo_237703.natSumInt (m + 1) (fun k => OMA.S_mo_237703.fglChiY y (k + 1 + 1) 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - (k + 1 + 1))) :=
          SH (m + 1) _
        have e3 : OMA.S_mo_237703.natSumInt (m + 1) (fun k => OMA.S_mo_237703.fglChiY y (k + 1 + 1) 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - (k + 1 + 1)))
            = OMA.S_mo_237703.fglChiY y 2 1 * OMA.S_mo_237703.chiYProj y m
              + OMA.S_mo_237703.natSumInt m (fun k => OMA.S_mo_237703.fglChiY y (k + 1 + 1 + 1) 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - (k + 1 + 1 + 1))) :=
          SH m _
        have e4 : OMA.S_mo_237703.natSumInt m (fun k => OMA.S_mo_237703.fglChiY y (k + 1 + 1 + 1) 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - (k + 1 + 1 + 1))) = 0 :=
          Z m _ (fun k _ => by
            show OMA.S_mo_237703.fglChiY y (k + 1 + 1 + 1) 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - (k + 1 + 1 + 1)) = 0
            rw [hB3 k, zero_mul])
        show OMA.S_mo_237703.natSumInt (m + 1 + 1 + 1) (fun k => OMA.S_mo_237703.fglChiY y k 1 * OMA.S_mo_237703.chiYProj y (m + 1 + 1 - k)) = OMA.S_mo_237703.fpsOne (m + 1 + 1)
        rw [e1, e2, e3, e4, hA0, hA1, hA2, oS (m + 1), cs (m + 1), ps (m + 1), cs m]
        ring
  have H6 : (∀ i j : Nat, OMA.S_mo_237703.fglChiY 0 i j = OMA.S_mo_237703.fglMul 1 i j) ∧
      (∀ n : Nat, OMA.S_mo_237703.chiYProj 0 n = 1) := by
    have IP : ∀ k : Nat, OMA.S_mo_237703.intPow (-(0 : Int)) k = if k = 0 then 1 else 0 := by
      intro k
      cases k with
      | zero => exact (if_pos rfl).symm
      | succ k =>
        show -(0 : Int) * OMA.S_mo_237703.intPow (-(0 : Int)) k = (if k + 1 = 0 then (1 : Int) else 0)
        rw [if_neg (by omega : ¬ k + 1 = 0), neg_zero, zero_mul]
    refine ⟨?_, ?_⟩
    · intro i j
      show (if i = j + 1 then OMA.S_mo_237703.intPow (-(0 : Int)) (j) else if j = i + 1 then OMA.S_mo_237703.intPow (-(0 : Int)) (i) else if i = j ∧ i ≥ 1 then ((0 : Int) - 1) * OMA.S_mo_237703.intPow (-(0 : Int)) (i - 1) else 0)
          = (if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then (1 : Int) else if i = 1 ∧ j = 1 then -1 else 0)
      rw [IP, IP, IP]
      split_ifs <;> omega
    · have Q : ∀ n : Nat, OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(0 : Int)) k) = 1 := by
        intro n
        induction n with
        | zero =>
          show (0 : Int) + 1 = 1
          norm_num
        | succ n ih =>
          have p : OMA.S_mo_237703.intPow (-(0 : Int)) (n + 1) = 0 := (IP (n + 1)).trans (if_neg (by omega))
          show OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(0 : Int)) k) + OMA.S_mo_237703.intPow (-(0 : Int)) (n + 1) = 1
          linarith
      intro n
      exact Q n
  have H7 : ∀ n : Nat, OMA.S_mo_237703.chiYProj 1 n = if n % 2 = 0 then 1 else 0 := by
    have Q : ∀ n : Nat, OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(1 : Int)) k) = (if n % 2 = 0 then (1 : Int) else 0)
        ∧ OMA.S_mo_237703.intPow (-(1 : Int)) (n + 1) = (if n % 2 = 0 then (-1 : Int) else 1) := by
      intro n
      induction n with
      | zero => exact ⟨by decide, by decide⟩
      | succ n ih =>
        by_cases h : n % 2 = 0
        · have a1 : OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(1 : Int)) k) = 1 := ih.1.trans (if_pos h)
          have a2 : OMA.S_mo_237703.intPow (-(1 : Int)) (n + 1) = -1 := ih.2.trans (if_pos h)
          have c : ¬ (n + 1) % 2 = 0 := by omega
          refine ⟨?_, ?_⟩
          · show OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(1 : Int)) k) + OMA.S_mo_237703.intPow (-(1 : Int)) (n + 1)
                = (if (n + 1) % 2 = 0 then (1 : Int) else 0)
            rw [if_neg c]
            linarith
          · show -(1 : Int) * OMA.S_mo_237703.intPow (-(1 : Int)) (n + 1) = (if (n + 1) % 2 = 0 then (-1 : Int) else 1)
            rw [if_neg c]
            linarith
        · have a1 : OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(1 : Int)) k) = 0 := ih.1.trans (if_neg h)
          have a2 : OMA.S_mo_237703.intPow (-(1 : Int)) (n + 1) = 1 := ih.2.trans (if_neg h)
          have c : (n + 1) % 2 = 0 := by omega
          refine ⟨?_, ?_⟩
          · show OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(1 : Int)) k) + OMA.S_mo_237703.intPow (-(1 : Int)) (n + 1)
                = (if (n + 1) % 2 = 0 then (1 : Int) else 0)
            rw [if_pos c]
            linarith
          · show -(1 : Int) * OMA.S_mo_237703.intPow (-(1 : Int)) (n + 1) = (if (n + 1) % 2 = 0 then (-1 : Int) else 1)
            rw [if_pos c]
            linarith
    intro n
    exact (Q n).1
  have H8 : ∀ n : Nat, OMA.S_mo_237703.chiYProj (-1) n = (n + 1 : Int) := by
    have P8 : ∀ k : Nat, OMA.S_mo_237703.intPow (-(-1 : Int)) k = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show -(-1 : Int) * OMA.S_mo_237703.intPow (-(-1 : Int)) k = 1
        linarith
    have Q : ∀ n : Nat, OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(-1 : Int)) k) = (n : Int) + 1 := by
      intro n
      induction n with
      | zero =>
        have a := P8 0
        have c : ((0 : Nat) : Int) = 0 := by omega
        show (0 : Int) + OMA.S_mo_237703.intPow (-(-1 : Int)) 0 = ((0 : Nat) : Int) + 1
        linarith
      | succ n ih =>
        have a := P8 (n + 1)
        have c : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
        show OMA.S_mo_237703.natSumInt (n + 1) (fun k => OMA.S_mo_237703.intPow (-(-1 : Int)) k) + OMA.S_mo_237703.intPow (-(-1 : Int)) (n + 1)
            = ((n + 1 : Nat) : Int) + 1
        linarith
    intro n
    exact Q n
  exact ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩

end OMA.MO237703

theorem OMA.solution : type_of% @OMA.S_mo_237703.main := by
  exact OMA.MO237703.main'
