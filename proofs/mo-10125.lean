import OMAStatements.S_mo_10125
import Mathlib

namespace OMA.MO10125

open OMA.S_mo_10125
open TrivSqZeroExt

noncomputable instance opMod : Module ℤ_[2]ᵐᵒᵖ ℚ_[2] :=
  Module.compHom ℚ_[2] ((RingHom.id ℤ_[2]).fromOpposite (fun _ _ => Commute.all _ _))

instance central : IsCentralScalar ℤ_[2] ℚ_[2] := ⟨fun _ _ => rfl⟩

abbrev B := TrivSqZeroExt ℤ_[2] ℚ_[2]

theorem localB : IsLocalRing B := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst, fst_sub, fst_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst

noncomputable def g : B →+* B :=
  (inlHom ℤ_[2] ℚ_[2]).comp (fstHom ℤ_[2] ℤ_[2] ℚ_[2] : B →+* ℤ_[2])

theorem g_apply (b : B) : g b = inl b.fst := rfl

theorem two_nonunit : ¬ IsUnit (inl (2 : ℤ_[2]) : B) := by
  rw [isUnit_iff_isUnit_fst, fst_inl]
  have h := PadicInt.p_nonunit (p := 2)
  rw [mem_nonunits_iff] at h
  exact_mod_cast h

theorem kills (R : Type) [CommRing R] (p : B →+* R) (hp : affinePoint p) (m : ℚ_[2]) :
    p (inr m) = 0 := by
  obtain ⟨n, hn⟩ := hp _ two_nonunit
  have h2 : (2 : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have e : (inr m : B) = inl ((2 : ℤ_[2]) ^ n) * inr (((2 : ℚ_[2]) ^ n)⁻¹ * m) := by
    rw [inl_mul_inr]
    congr 1
    rw [Algebra.smul_def, map_pow, map_ofNat, mul_inv_cancel_left₀ h2]
  have e1 : (inl ((2 : ℤ_[2]) ^ n) : B) = (inl 2 : B) ^ n :=
    map_pow (inlHom ℤ_[2] ℚ_[2]) 2 n
  rw [e, map_mul, e1, map_pow, hn, zero_mul]

theorem main' : ∃ (A B : Type) (ra : CommRing A) (rb : CommRing B),
      letI := ra
      letI := rb
      IsLocalRing A ∧ IsLocalRing B ∧
        ∃ f g : A →+* B, IsLocalHom f ∧ IsLocalHom g ∧ f ≠ g ∧
          ∀ (R : Type) [CommRing R] (p : B →+* R),
            affinePoint p → p.comp f = p.comp g := by
  refine ⟨B, B, inferInstance, inferInstance, localB, localB, RingHom.id B, g,
    ⟨fun a h => h⟩, ⟨fun b h => ?_⟩, ?_, ?_⟩
  · rw [g_apply, isUnit_iff_isUnit_fst, fst_inl] at h
    exact isUnit_iff_isUnit_fst.mpr h
  · intro h
    have h1 := congrArg (fun φ : B →+* B => (φ (inr 1)).snd) h
    simp [g_apply] at h1
  · intro R _ p hp
    ext b
    show p b = p (g b)
    conv_lhs => rw [← inl_fst_add_inr_snd_eq b]
    rw [map_add, kills R p hp, add_zero, g_apply]

end OMA.MO10125

theorem OMA.solution : type_of% @OMA.S_mo_10125.main := by
  exact OMA.MO10125.main'
