import OMAStatements.S_mo_42046_c2
import Mathlib

namespace MO42046C2

theorem val_eq (p n : ℕ) (hp : p.Prime) :
    (n - (Nat.digits p n).sum) / (p - 1) = padicValNat p n.factorial := by
  have := Fact.mk hp
  rw [← sub_one_mul_padicValNat_factorial]
  have : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.mul_div_cancel_left _ this

end MO42046C2

theorem OMA.solution : type_of% @OMA.S_mo_42046_c2.main := by
  intro p n hp
  have := Fact.mk hp
  rw [MO42046C2.val_eq p n hp]
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p n.factorial ∣ n.factorial)
  have hpos : 0 < p := hp.pos
  refine ⟨fun i hi => ?_, ?_⟩
  · have h1 : p ^ (i + 1) ∣ n.factorial :=
      (Nat.pow_dvd_pow p (by omega)).trans pow_padicValNat_dvd
    obtain ⟨k, hk⟩ := h1
    rw [hk, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hpos i)]
    simp
  · intro h
    have hns := pow_succ_padicValNat_not_dvd (p := p) hne
    generalize padicValNat p n.factorial = v at hm h hns
    apply hns
    have hdiv : n.factorial / p ^ v = m := by
      rw [hm, Nat.mul_div_cancel_left _ (pow_pos hpos _)]
    rw [hdiv] at h
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    exact ⟨c, by rw [hm, hc, pow_succ]; ring⟩
