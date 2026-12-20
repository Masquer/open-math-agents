import OMAStatements.S_mo_195001
import Mathlib

namespace OMA.MO195001

open OMA.S_mo_195001

open OMA.S_mo_195001

theorem main' : 
    ∀ (k : ℕ), 1 ≤ k →
    (∀ {T : Type} [AddCommGroup T],
      (∀ s t : T, same (wind k s) (wind k t) ↔ s = t ∨ s = -t) ∧
      (∀ t : T, wind k t = (-(wind k t).1, -(wind k t).2) ↔ t+t = 0) ∧
      (∀ H : T → Prop, (∀ t, H t ∨ H (-t)) →
        ∀ p : T × T, (∃ t, H t ∧ same p (wind k t)) ↔ ∃ t, p = wind k t)) ∧
    continuant (2*k) = (2:ℤ)*k+1 ∧ 1 < continuant (2*k)
    := by
  intro k hk
  refine ⟨?_, ?_⟩
  · intro T _
    simp only [OMA.S_mo_195001.same, OMA.S_mo_195001.wind, Prod.mk.injEq]
    refine ⟨fun s t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩, fun H hH p => ⟨?_, ?_⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1] at h2
        exact Or.inl (add_left_cancel h2)
      · rw [h1, neg_nsmul, neg_add] at h2
        exact Or.inr (add_left_cancel h2)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨by abel, ?_⟩
        rw [← neg_add, neg_nsmul, ← neg_add]
    · rintro ⟨h1, h2⟩
      have h3 : (t + t) + (t + t) = 0 := eq_neg_iff_add_eq_zero.mp h1
      have h4 : k • (t + t) + k • (t + t) = 0 := by rw [← nsmul_add, h3, nsmul_zero]
      have h5 : (k • (t + t) + t) + (k • (t + t) + t) = 0 := eq_neg_iff_add_eq_zero.mp h2
      calc t + t = (k • (t + t) + t) + (k • (t + t) + t) - (k • (t + t) + k • (t + t)) := by abel
        _ = 0 := by rw [h5, h4, sub_zero]
    · intro h
      rw [h, nsmul_zero, zero_add]
      exact ⟨neg_zero.symm, eq_neg_iff_add_eq_zero.mpr h⟩
    · rintro ⟨t, -, (rfl | rfl)⟩
      · exact ⟨t, rfl⟩
      · refine ⟨-t, ?_⟩
        rw [← neg_add, neg_nsmul, ← neg_add]
    · rintro ⟨t, rfl⟩
      rcases hH t with h | h
      · exact ⟨t, h, Or.inl rfl⟩
      · refine ⟨-t, h, Or.inr ?_⟩
        rw [← neg_add, neg_nsmul, ← neg_add, neg_neg, neg_neg]
  · have hc : ∀ n : ℕ, OMA.S_mo_195001.continuant n = (n : ℤ) + 1 ∧ OMA.S_mo_195001.continuant (n + 1) = (n : ℤ) + 2 := by
      intro n
      induction n with
      | zero => constructor <;> simp [OMA.S_mo_195001.continuant]
      | succ j ih =>
        have e : OMA.S_mo_195001.continuant (j + 1 + 1) = 2 * OMA.S_mo_195001.continuant (j + 1) - OMA.S_mo_195001.continuant j := rfl
        refine ⟨?_, ?_⟩
        · rw [ih.2]
          omega
        · rw [e, ih.1, ih.2]
          omega
    have h := (hc (2 * k)).1
    refine ⟨?_, ?_⟩
    · rw [h]
      omega
    · rw [h]
      omega

end OMA.MO195001

theorem OMA.solution : type_of% @OMA.S_mo_195001.main := by
  exact OMA.MO195001.main'
