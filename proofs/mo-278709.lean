import OMAStatements.S_mo_278709
import Mathlib

namespace OMA.MO278709

open OMA.S_mo_278709

open OMA.S_mo_278709

open TrivSqZeroExt
theorem main' : 
    ∀ {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* DualNumber B) (I : Ideal A) (e : A),
    (∃ n : ℕ, I^n = ⊥) →
    (∀ x, x ∈ I ↔ fst (φ x) = 0) →
    (∀ y : B, ∃ x, fst (φ x) = y) →
    e*e = 0 → φ e = DualNumber.eps →
    I ≤ Ideal.span {e} ⊔ I*I →
    I = Ideal.span {e} ∧ Function.Bijective φ
    := by
  intro A B _ _ φ I e hnil hI hsurj he heps hle
  have heI : e ∈ I := (hI e).mpr (by rw [heps]; exact DualNumber.fst_eps)
  have hk : ∀ k : ℕ, I ≤ Ideal.span {e} ⊔ I ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact le_sup_of_le_right le_top
    | succ k ih =>
      refine le_trans hle (sup_le le_sup_left ?_)
      calc I * I ≤ (Ideal.span {e} ⊔ I ^ k) * I := Ideal.mul_mono ih le_rfl
        _ = Ideal.span {e} * I ⊔ I ^ k * I := Ideal.sup_mul _ _ _
        _ ≤ Ideal.span {e} ⊔ I ^ (k + 1) := sup_le_sup Ideal.mul_le_left (pow_succ I k).ge
  obtain ⟨n, hn⟩ := hnil
  have hIle : I ≤ Ideal.span {e} := by
    have h := hk n
    rw [hn, sup_bot_eq] at h
    exact h
  have hIe : I = Ideal.span {e} := le_antisymm hIle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr heI))
  refine ⟨hIe, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hxI : x ∈ I := (hI x).mpr (by rw [hx, TrivSqZeroExt.fst_zero])
    rw [hIe] at hxI
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hxI
    rw [map_mul, heps] at hx
    have h1 : fst (φ a) = 0 := by
      have h := congrArg snd hx
      simpa using h
    have haI : a ∈ I := (hI a).mpr h1
    rw [hIe] at haI
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp haI
    rw [mul_assoc, he, mul_zero]
  · intro y
    obtain ⟨xb, hxb⟩ := hsurj (fst y)
    obtain ⟨xc, hxc⟩ := hsurj (snd y - snd (φ xb))
    refine ⟨xb + xc * e, ?_⟩
    rw [map_add, map_mul, heps]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hxb]
    · simp [hxc]

end OMA.MO278709

theorem OMA.solution : type_of% @OMA.S_mo_278709.main := by
  exact OMA.MO278709.main'
