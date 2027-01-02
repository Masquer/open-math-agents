import OMAStatements.S_mo_402600_c2
import Mathlib

namespace PowTestW3g

theorem cyclic_pow_iff {G : Type} [CommGroup G] [Fintype G] [IsCyclic G] (n : ℕ) (g : G) :
    (∃ x : G, x ^ n = g) ↔ g ^ (Fintype.card G / Nat.gcd n (Fintype.card G)) = 1 := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := G)
  have hm : orderOf γ = Fintype.card G := (orderOf_eq_card_of_forall_mem_zpowers hγ).trans Nat.card_eq_fintype_card
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hγm : γ ^ Fintype.card G = 1 := hm ▸ pow_orderOf_eq_one γ
  have hdm : Nat.gcd n (Fintype.card G) ∣ Fintype.card G := Nat.gcd_dvd_right _ _
  have hdn : Nat.gcd n (Fintype.card G) ∣ n := Nat.gcd_dvd_left _ _
  constructor
  · rintro ⟨x, rfl⟩
    rw [← pow_mul]
    obtain ⟨j, hj⟩ := hγ x
    have hj' : γ ^ j = x := hj
    subst hj'
    have e : n * (Fintype.card G / Nat.gcd n (Fintype.card G))
        = Fintype.card G * (n / Nat.gcd n (Fintype.card G)) := by
      rw [← Nat.mul_div_assoc _ hdm, ← Nat.mul_div_assoc _ hdn, mul_comm]
    have h1 : (γ ^ j) ^ Fintype.card G = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hγm, one_zpow]
    rw [e, pow_mul, h1, one_pow]
  · intro h
    obtain ⟨i, hi⟩ := hγ g
    have hi' : γ ^ i = g := hi
    subst hi'
    have hdpos : 0 < Nat.gcd n (Fintype.card G) := Nat.gcd_pos_of_pos_right n hpos
    have hqpos : 0 < Fintype.card G / Nat.gcd n (Fintype.card G) :=
      Nat.div_pos (Nat.le_of_dvd hpos hdm) hdpos
    have h1 : ((Fintype.card G : ℕ) : ℤ) ∣
        i * ((Fintype.card G / Nat.gcd n (Fintype.card G) : ℕ) : ℤ) := by
      have := orderOf_dvd_iff_zpow_eq_one.mpr (show γ ^ (i *
        ((Fintype.card G / Nat.gcd n (Fintype.card G) : ℕ) : ℤ)) = 1 by
          rw [zpow_mul, zpow_natCast]; exact h)
      rw [hm] at this
      exact this
    have h2 : ((Nat.gcd n (Fintype.card G) : ℕ) : ℤ) ∣ i := by
      have hmd : ((Fintype.card G : ℕ) : ℤ) = ((Nat.gcd n (Fintype.card G) : ℕ) : ℤ) *
          ((Fintype.card G / Nat.gcd n (Fintype.card G) : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdm).symm
      rw [hmd] at h1
      have hne : ((Fintype.card G / Nat.gcd n (Fintype.card G) : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast hqpos.ne'
      exact (mul_dvd_mul_iff_right hne).mp h1
    obtain ⟨c, rfl⟩ := h2
    refine ⟨γ ^ (Nat.gcdA n (Fintype.card G) * c), ?_⟩
    have hb := Nat.gcd_eq_gcd_ab n (Fintype.card G)
    rw [← zpow_natCast, ← zpow_mul]
    have e : Nat.gcdA n (Fintype.card G) * c * (n : ℤ)
        = ((Nat.gcd n (Fintype.card G) : ℕ) : ℤ) * c
          - ((Fintype.card G : ℕ) : ℤ) * (Nat.gcdB n (Fintype.card G) * c) := by
      rw [hb]; ring
    rw [e, zpow_sub, zpow_mul γ ((Fintype.card G : ℕ) : ℤ), zpow_natCast, hγm, one_zpow,
      inv_one, mul_one]

end PowTestW3g

open PowTestW3g in
theorem OMA.solution : type_of% @OMA.S_mo_402600_c2.main := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro p _ n a ha
  have hc : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have key := cyclic_pow_iff n (Units.mk0 a ha)
  rw [hc] at key
  have e1 : (∃ x : ZMod p, x ^ n = a) ↔ ∃ x : (ZMod p)ˣ, x ^ n = Units.mk0 a ha := by
    constructor
    · rintro ⟨x, hx⟩
      by_cases h0 : x = 0
      · subst h0
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          refine ⟨1, ?_⟩
          ext
          simp only [pow_zero] at hx
          simp [← hx]
        · rw [zero_pow hn.ne'] at hx
          exact absurd hx.symm ha
      · refine ⟨Units.mk0 x h0, ?_⟩
        ext
        simp [hx]
    · rintro ⟨x, hx⟩
      refine ⟨(x : ZMod p), ?_⟩
      rw [← Units.val_pow_eq_pow_val, hx, Units.val_mk0]
  have e2 : a ^ ((p - 1) / Nat.gcd n (p - 1)) = 1 ↔
      (Units.mk0 a ha) ^ ((p - 1) / Nat.gcd n (p - 1)) = 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
  rw [e1, e2]
  exact key
