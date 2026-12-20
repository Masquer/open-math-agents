import OMAStatements.S_mo_513186
import Mathlib

namespace OMA.MO513186

open OMA.S_mo_513186

open OMA.S_mo_513186

theorem main' : 
    (∀ n, emptyAfterInvertingTwo (test n)) ∧
    ∀ (Center Chart : Type) (inside : Chart → Center → Prop)
      (eq : Chart → Nat → Nat → Prop),
      (∀ p, ∃ i, inside i p) →
      (∀ i, emptyAfterInvertingTwo (eq i)) →
      (∀ p q : Center, p=q) →
      ¬ (∀ n, emptyAfterInvertingTwo (test n) →
         ∃ p, ∀ i, inside i p → ∀ a b, eq i a b → test n a b)
    := by
  have h1 : ∀ n, OMA.S_mo_513186.emptyAfterInvertingTwo (OMA.S_mo_513186.test n) := by
    intro n
    show ∃ k : Nat, (2 ^ k * 1) % 2 ^ (n + 1) = (2 ^ k * 0) % 2 ^ (n + 1)
    exact ⟨n + 1, by simp⟩
  refine ⟨h1, ?_⟩
  intro Center Chart inside eq hcov hemp hone H
  obtain ⟨p0, -⟩ := H 0 (h1 0)
  obtain ⟨i0, hi0⟩ := hcov p0
  obtain ⟨k0, hk0⟩ := hemp i0
  obtain ⟨p, hp⟩ := H k0 (h1 k0)
  have hin : inside i0 p := by
    rw [hone p p0]
    exact hi0
  have ht : (2 ^ k0 * 1) % 2 ^ (k0 + 1) = (2 ^ k0 * 0) % 2 ^ (k0 + 1) := hp i0 hin _ _ hk0
  have hpos : 0 < 2 ^ k0 := Nat.pow_pos (by norm_num)
  have hlt : 2 ^ k0 < 2 ^ (k0 + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k0)
  rw [Nat.mul_one, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at ht
  omega

end OMA.MO513186

theorem OMA.solution : type_of% @OMA.S_mo_513186.main := by
  exact OMA.MO513186.main'
