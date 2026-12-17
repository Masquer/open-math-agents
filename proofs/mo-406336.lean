import OMAStatements.S_mo_406336
import Mathlib

namespace OMA.MO406336

open OMA.S_mo_406336

open OMA.S_mo_406336

theorem main' : 
    (∀ (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R),
      baseChangeEuler s α T = eulerPoly α T * eulerPoly (twistParams (quadSign s) α) T) ∧
    (∀ (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R),
      baseChangeEuler s (twistParams (quadSign s) α) T = baseChangeEuler s α T) ∧
    (∀ (R : Type) [CommRing R] (β₁ β₂ : List R) (T : R),
      automorphicIndEuler .split β₁ β₂ T = eulerPoly β₁ T * eulerPoly β₂ T ∧
      automorphicIndEuler .split β₁ β₂ T = automorphicIndEuler .split β₂ β₁ T) ∧
    (∀ (R : Type) [CommRing R] (β₁ β₂ γ : List R) (T : R),
      automorphicIndEuler .inert β₁ β₂ (-T) = automorphicIndEuler .inert β₁ β₂ T ∧
      (β₁ = γ.map (fun g => g * g) →
        automorphicIndEuler .inert β₁ β₂ T = eulerPoly (γ ++ twistParams (-1) γ) T)) ∧
    (∀ (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R),
      baseChangeEuler s α T = eulerPoly (α ++ twistParams (quadSign s) α) T)
    := by
  have hA : ∀ (R : Type) [CommRing R] (α β : List R) (T : R),
      OMA.S_mo_406336.eulerPoly (α ++ β) T
        = OMA.S_mo_406336.eulerPoly α T * OMA.S_mo_406336.eulerPoly β T := by
    intro R _ α β T
    induction α with
    | nil =>
      show OMA.S_mo_406336.eulerPoly β T = 1 * OMA.S_mo_406336.eulerPoly β T
      rw [one_mul]
    | cons a as ih =>
      show (1 - a * T) * OMA.S_mo_406336.eulerPoly (as ++ β) T
        = (1 - a * T) * OMA.S_mo_406336.eulerPoly as T * OMA.S_mo_406336.eulerPoly β T
      rw [ih, mul_assoc]
  have hB : ∀ (R : Type) [CommRing R] (α : List R),
      OMA.S_mo_406336.twistParams 1 α = α := by
    intro R _ α
    induction α with
    | nil => rfl
    | cons a as ih =>
      show (1 * a) :: OMA.S_mo_406336.twistParams 1 as = a :: as
      rw [ih, one_mul]
  have hC : ∀ (R : Type) [CommRing R] (α : List R) (T : R),
      OMA.S_mo_406336.eulerPoly (α.map (fun a => a * a)) (T * T)
        = OMA.S_mo_406336.eulerPoly α T
          * OMA.S_mo_406336.eulerPoly (OMA.S_mo_406336.twistParams (-1) α) T := by
    intro R _ α T
    induction α with
    | nil => exact (one_mul (1 : R)).symm
    | cons a as ih =>
      show (1 - a * a * (T * T)) * OMA.S_mo_406336.eulerPoly (as.map (fun a => a * a)) (T * T)
        = (1 - a * T) * OMA.S_mo_406336.eulerPoly as T
          * ((1 - (-1 * a) * T)
            * OMA.S_mo_406336.eulerPoly (OMA.S_mo_406336.twistParams (-1) as) T)
      rw [ih]
      ring
  have hD : ∀ (R : Type) [CommRing R] (α : List R),
      (OMA.S_mo_406336.twistParams (-1) α).map (fun a => a * a) = α.map (fun a => a * a) := by
    intro R _ α
    induction α with
    | nil => rfl
    | cons a as ih =>
      have e : (-1 * a) * (-1 * a) = a * a := by ring
      show ((-1 * a) * (-1 * a)) :: (OMA.S_mo_406336.twistParams (-1) as).map (fun a => a * a)
        = (a * a) :: as.map (fun a => a * a)
      rw [ih, e]
  have p1 : ∀ (R : Type) [CommRing R] (s : OMA.S_mo_406336.SplitType) (α : List R) (T : R),
      OMA.S_mo_406336.baseChangeEuler s α T = OMA.S_mo_406336.eulerPoly α T
        * OMA.S_mo_406336.eulerPoly
          (OMA.S_mo_406336.twistParams (OMA.S_mo_406336.quadSign s) α) T := by
    intro R _ s α T
    cases s with
    | split =>
      show OMA.S_mo_406336.eulerPoly α T * OMA.S_mo_406336.eulerPoly α T
        = OMA.S_mo_406336.eulerPoly α T
          * OMA.S_mo_406336.eulerPoly (OMA.S_mo_406336.twistParams 1 α) T
      rw [hB]
    | inert => exact hC R α T
  have p2 : ∀ (R : Type) [CommRing R] (s : OMA.S_mo_406336.SplitType) (α : List R) (T : R),
      OMA.S_mo_406336.baseChangeEuler s
        (OMA.S_mo_406336.twistParams (OMA.S_mo_406336.quadSign s) α) T
        = OMA.S_mo_406336.baseChangeEuler s α T := by
    intro R _ s α T
    cases s with
    | split =>
      show OMA.S_mo_406336.baseChangeEuler OMA.S_mo_406336.SplitType.split
          (OMA.S_mo_406336.twistParams 1 α) T
        = OMA.S_mo_406336.baseChangeEuler OMA.S_mo_406336.SplitType.split α T
      rw [hB]
    | inert =>
      show OMA.S_mo_406336.eulerPoly
          ((OMA.S_mo_406336.twistParams (-1) α).map (fun a => a * a)) (T * T)
        = OMA.S_mo_406336.eulerPoly (α.map (fun a => a * a)) (T * T)
      rw [hD]
  have p5 : ∀ (R : Type) [CommRing R] (s : OMA.S_mo_406336.SplitType) (α : List R) (T : R),
      OMA.S_mo_406336.baseChangeEuler s α T = OMA.S_mo_406336.eulerPoly
        (α ++ OMA.S_mo_406336.twistParams (OMA.S_mo_406336.quadSign s) α) T := by
    intro R _ s α T
    rw [hA]
    exact p1 R s α T
  refine ⟨p1, p2, ?_, ?_, p5⟩
  · intro R _ β₁ β₂ T
    constructor
    · exact hA R β₁ β₂ T
    · show OMA.S_mo_406336.eulerPoly (β₁ ++ β₂) T = OMA.S_mo_406336.eulerPoly (β₂ ++ β₁) T
      rw [hA, hA, mul_comm]
  · intro R _ β₁ β₂ γ T
    constructor
    · show OMA.S_mo_406336.eulerPoly β₁ (-T * -T) = OMA.S_mo_406336.eulerPoly β₁ (T * T)
      rw [neg_mul_neg]
    · intro h
      show OMA.S_mo_406336.eulerPoly β₁ (T * T)
        = OMA.S_mo_406336.eulerPoly (γ ++ OMA.S_mo_406336.twistParams (-1) γ) T
      rw [h, hA]
      exact hC R γ T

end OMA.MO406336

theorem OMA.solution : type_of% @OMA.S_mo_406336.main := by
  exact OMA.MO406336.main'
