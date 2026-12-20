import OMAStatements.S_mo_256361
import Mathlib

namespace OMA.MO256361

open OMA.S_mo_256361

open OMA.S_mo_256361

theorem main' : 
    ∀ (R : Type) [CommRing R] [IsDomain R],
    Function.Surjective (diag (R := R)) ∧
    (∀ f : S R, diag f = 0 ↔ ∃ a b : S R, f = u * a + v * b) ∧
    (∀ a b : S R, u * a + v * b = 0 ↔ ∃ t : S R, a = -v * t ∧ b = u * t) ∧
    Function.Injective (fun t : S R => (-v * t, u * t)) ∧
    (∀ a b : S R, -v * a + u * b = 0 ↔ ∃ t : S R, a = u * t ∧ b = v * t) ∧
    ¬ Nonempty (R ≃ {t : S R // u * t = 0 ∧ v * t = 0})
    := by
  intro R _ _
  have hX : (Polynomial.X : Polynomial (Polynomial R)) ≠ 0 := Polynomial.X_ne_zero
  have hu : (Polynomial.C Polynomial.X : Polynomial (Polynomial R)) ≠ 0 := fun h => Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp h)
  have hdiv : ∀ (T : Type) [CommRing T] (g : Polynomial T), g.coeff 0 = 0 → ∃ g2 : Polynomial T, g = Polynomial.X * g2 := by
    intro T _ g h
    refine ⟨g.divX, ?_⟩
    have h2 := Polynomial.divX_mul_X_add g
    rw [h, Polynomial.C_0, add_zero] at h2
    rw [mul_comm]
    exact h2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨Polynomial.C (Polynomial.C r), by simp [OMA.S_mo_256361.diag]⟩
  · intro f
    constructor
    · intro h
      obtain ⟨c2, hc2⟩ := hdiv R (f.coeff 0) h
      refine ⟨Polynomial.C c2, f.divX, ?_⟩
      have h2 := Polynomial.divX_mul_X_add f
      show f = Polynomial.C Polynomial.X * Polynomial.C c2 + Polynomial.X * f.divX
      rw [← Polynomial.C_mul, ← hc2, mul_comm Polynomial.X f.divX, add_comm]
      exact h2.symm
    · rintro ⟨a, b, rfl⟩
      simp [OMA.S_mo_256361.diag, OMA.S_mo_256361.u, OMA.S_mo_256361.v]
  · intro a b
    constructor
    · intro h
      have h0 : a.coeff 0 = 0 := by
        have h1 := congrArg (fun p : Polynomial (Polynomial R) => p.coeff 0) h
        have h2 : Polynomial.X * a.coeff 0 = 0 := by simpa [OMA.S_mo_256361.u, OMA.S_mo_256361.v] using h1
        exact (mul_eq_zero.mp h2).resolve_left Polynomial.X_ne_zero
      obtain ⟨a2, ha2⟩ := hdiv (Polynomial R) a h0
      have h3 : Polynomial.X * (Polynomial.C Polynomial.X * a2 + b) = 0 := by
        have h4 : Polynomial.C Polynomial.X * a + Polynomial.X * b = 0 := h
        rw [ha2] at h4
        linear_combination h4
      have h5 := (mul_eq_zero.mp h3).resolve_left hX
      refine ⟨-a2, ?_, ?_⟩
      · show a = -Polynomial.X * -a2
        rw [ha2]
        ring
      · show b = Polynomial.C Polynomial.X * -a2
        linear_combination h5
    · rintro ⟨t, rfl, rfl⟩
      show Polynomial.C Polynomial.X * (-Polynomial.X * t) + Polynomial.X * (Polynomial.C Polynomial.X * t) = 0
      ring
  · intro t1 t2 h
    have h1 : OMA.S_mo_256361.u * t1 = OMA.S_mo_256361.u * t2 := congrArg Prod.snd h
    exact mul_left_cancel₀ hu h1
  · intro a b
    constructor
    · intro h
      have h0 : b.coeff 0 = 0 := by
        have h1 := congrArg (fun p : Polynomial (Polynomial R) => p.coeff 0) h
        have h2 : Polynomial.X * b.coeff 0 = 0 := by simpa [OMA.S_mo_256361.u, OMA.S_mo_256361.v] using h1
        exact (mul_eq_zero.mp h2).resolve_left Polynomial.X_ne_zero
      obtain ⟨b2, hb2⟩ := hdiv (Polynomial R) b h0
      refine ⟨b2, ?_, hb2⟩
      have h3 : Polynomial.X * (Polynomial.C Polynomial.X * b2 - a) = 0 := by
        have h4 : -Polynomial.X * a + Polynomial.C Polynomial.X * b = 0 := h
        rw [hb2] at h4
        linear_combination h4
      have h5 := (mul_eq_zero.mp h3).resolve_left hX
      show a = Polynomial.C Polynomial.X * b2
      linear_combination (-1 : Polynomial (Polynomial R)) * h5
    · rintro ⟨t, rfl, rfl⟩
      show -Polynomial.X * (Polynomial.C Polynomial.X * t) + Polynomial.C Polynomial.X * (Polynomial.X * t) = 0
      ring
  · rintro ⟨e⟩
    have hz : ∀ t : {t : Polynomial (Polynomial R) // OMA.S_mo_256361.u * t = 0 ∧ OMA.S_mo_256361.v * t = 0}, t.val = 0 := by
      intro t
      exact (mul_eq_zero.mp t.property.2).resolve_left hX
    have h01 : e 0 = e 1 := Subtype.ext ((hz (e 0)).trans (hz (e 1)).symm)
    exact zero_ne_one (e.injective h01)

end OMA.MO256361

theorem OMA.solution : type_of% @OMA.S_mo_256361.main := by
  exact OMA.MO256361.main'
