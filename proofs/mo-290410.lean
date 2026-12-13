import OMAStatements.S_mo_290410
import Mathlib

namespace OMA.MO290410

open OMA.S_mo_290410

open OMA.S_mo_290410

theorem main' : ¬ (
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (f : A →+ B) (g : B →+ C),
      Function.Injective f →
      Function.Surjective g →
      (∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) →
      (∀ (n : ℕ), n ≠ 0 → ∀ x : A, n • x = 0 → x = 0) →
      (∀ (n : ℕ), n ≠ 0 → ∀ x : B, n • x = 0 → x = 0) →
      (∀ (n : ℕ), n ≠ 0 → ∀ x : C, n • x = 0 → x = 0)
   ) := by
  intro h
  have hA : ∀ (n : ℕ), n ≠ 0 → ∀ x : ℤ, n • x = 0 → x = 0 := by
    intro n hn x hx
    rw [nsmul_eq_mul] at hx
    rcases mul_eq_zero.mp hx with h1 | h1
    · exact absurd (by exact_mod_cast h1) hn
    · exact h1
  have hinj : Function.Injective (AddMonoidHom.mulLeft (2 : ℤ)) := by
    intro a b hab
    simpa using hab
  have hsurj : Function.Surjective (Int.castAddHom (ZMod 2)) := by
    intro c
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective c
    exact ⟨z, hz⟩
  have hex : ∀ b : ℤ, (Int.castAddHom (ZMod 2)) b = 0 ↔
      ∃ a : ℤ, (AddMonoidHom.mulLeft (2 : ℤ)) a = b := by
    intro b
    rw [Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by simp [hc]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa using ha.symm⟩
  have h2 := h ℤ ℤ (ZMod 2) (AddMonoidHom.mulLeft (2 : ℤ)) (Int.castAddHom (ZMod 2)) hinj hsurj hex
    hA hA 2 (by norm_num) 1 (by decide)
  exact absurd h2 (by decide)

end OMA.MO290410

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290410.main) := by
  exact OMA.MO290410.main'
