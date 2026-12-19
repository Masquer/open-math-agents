import OMAStatements.S_mo_455962
import Mathlib

namespace OMA.MO455962

open OMA.S_mo_455962

open OMA.S_mo_455962

open OMA.S_mo_455962
theorem main' : 
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
    (∀ X : V →ₗ[K] Ambient K V, isotropicLift X ↔ ∀ x y, symbol X x y = symbol X y x) ∧
    (∀ B : V →ₗ[K] Module.Dual K V, (∀ x y, B x y = B y x) →
      ∃ X : V →ₗ[K] Ambient K V, isotropicLift X ∧ symbol X = B) ∧
    (∀ X Y : V →ₗ[K] Ambient K V, symbol X = symbol Y ↔ sameDeformation X Y) ∧
    (∀ (X Y : V →ₗ[K] Ambient K V) (a : K), symbol (X + a • Y) = symbol X + a • symbol Y) ∧
    (∀ (T : Ambient K V ≃ₗ[K] Ambient K V) (e : V ≃ₗ[K] V),
      (∀ u v, pairing (T u) (T v) = pairing u v) →
      (∀ x, T (x,0) = (e x,0)) →
      ∀ (X Y : V →ₗ[K] Ambient K V), (∀ x, Y (e x) = T (X x)) →
      ∀ x y, symbol Y (e x) (e y) = symbol X x y)
    := by
  intro K V _ _ _
  have hpair : ∀ (X : V →ₗ[K] Ambient K V) (x y : V), pairing (X x) (y, 0) + pairing (x, 0) (X y) = symbol X x y - symbol X y x := by
    intro X x y
    show ((X x).2 y - (0 : Module.Dual K V) (X x).1) + ((0 : Module.Dual K V) (X y).1 - (X y).2 x) = (X x).2 y - (X y).2 x
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X
    constructor
    · intro h x y
      have h1 := h x y
      rw [hpair] at h1
      exact sub_eq_zero.mp h1
    · intro h x y
      rw [hpair, h x y, sub_self]
  · intro B hB
    refine ⟨(LinearMap.inr K V (Module.Dual K V)).comp B, ?_, ?_⟩
    · intro x y
      rw [hpair]
      show B x y - B y x = 0
      rw [hB x y, sub_self]
    · exact LinearMap.ext fun x => rfl
  · intro X Y
    constructor
    · intro h
      refine ⟨(LinearMap.fst K V (Module.Dual K V)).comp (X - Y), fun x => ?_⟩
      have h2 : (X x).2 = (Y x).2 := LinearMap.congr_fun h x
      refine Prod.ext ?_ ?_
      · show (X x).1 = (Y x).1 + ((X x).1 - (Y x).1)
        abel
      · show (X x).2 = (Y x).2 + 0
        rw [add_zero]
        exact h2
    · rintro ⟨A, hA⟩
      refine LinearMap.ext fun x => ?_
      show (X x).2 = (Y x).2
      rw [hA x]
      show (Y x).2 + 0 = (Y x).2
      rw [add_zero]
  · intro X Y a
    exact LinearMap.ext fun x => rfl
  · intro T e hT hTe X Y hXY x y
    have h1 : symbol Y (e x) (e y) = pairing (T (X x)) (T (y, 0)) := by
      rw [hTe y]
      show (Y (e x)).2 (e y) = (T (X x)).2 (e y) - (0 : Module.Dual K V) (T (X x)).1
      rw [hXY x, LinearMap.zero_apply, sub_zero]
    rw [h1, hT]
    show (X x).2 y - (0 : Module.Dual K V) (X x).1 = (X x).2 y
    rw [LinearMap.zero_apply, sub_zero]

end OMA.MO455962

theorem OMA.solution : type_of% @OMA.S_mo_455962.main := by
  exact OMA.MO455962.main'
