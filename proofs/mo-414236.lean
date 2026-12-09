import OMAStatements.S_mo_414236
import Mathlib

namespace OMA.MO414236

theorem const_of_no_zero (n : ℕ) (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ z, MvPolynomial.eval z p ≠ 0) : ∃ c : ℂ, p = MvPolynomial.C c := by
  have hunit : IsUnit p := by
    by_contra hnu
    have hne : Ideal.span ({p} : Set (MvPolynomial (Fin n) ℂ)) ≠ ⊤ := by
      rwa [Ne, Ideal.span_singleton_eq_top]
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x, hx⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
    have hpM : p ∈ M := hle (Ideal.subset_span rfl)
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpM
    have he : MvPolynomial.aeval x p = MvPolynomial.eval x p := by
      rw [MvPolynomial.aeval_def]
      rfl
    exact hp x (he.symm.trans hpM)
  obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
  exact ⟨r, hr⟩

theorem sep (n : ℕ) (a : Fin n → ℂ) (T : Finset (Fin n → ℂ)) (ha : a ∉ T) :
    ∃ h : (Fin n → ℂ) → ℂ, Differentiable ℂ h ∧ (∀ t ∈ T, h t = 0) ∧ h a ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, differentiable_const _, by simp, one_ne_zero⟩
  | insert b T' hb ih =>
    have hab : a ≠ b := fun h => ha (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    obtain ⟨h, hd, h0, hne⟩ := ih (fun h => ha (Finset.mem_insert_of_mem h))
    refine ⟨fun z => (z i - b i) * h z, ?_, ?_, ?_⟩
    · exact ((differentiable_apply i).sub_const _).mul hd
    · intro t ht
      rcases Finset.mem_insert.mp ht with h1 | ht
      · rw [h1]; simp
      · simp [h0 t ht]
    · exact mul_ne_zero (sub_ne_zero.mpr hi) hne

theorem interp (n : ℕ) (g : (Fin n → ℂ) → ℂ) (T : Finset (Fin n → ℂ)) :
    ∃ G : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ ∀ t ∈ T, G t = g t := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, differentiable_const _, by simp⟩
  | insert a T' ha ih =>
    obtain ⟨G0, hG0, hval⟩ := ih
    obtain ⟨h, hd, h0, hne⟩ := sep n a T' ha
    refine ⟨fun z => G0 z + (g a - G0 a) / h a * h z, hG0.add (hd.const_mul _), ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with h1 | ht
    · rw [h1]
      show G0 a + (g a - G0 a) / h a * h a = g a
      rw [div_mul_cancel₀ _ hne]
      ring
    · show G0 t + (g a - G0 a) / h a * h t = g t
      rw [h0 t ht, hval t ht]
      ring

theorem main' : ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ), (∀ z ∈ S, f z ≠ 0) →
    ((∃ p : MvPolynomial (Fin n) ℂ, (∀ z, MvPolynomial.eval z p ≠ 0) ∧
        ∀ z ∈ S, MvPolynomial.eval z p = f z) ↔ ∃ c : ℂ, ∀ z ∈ S, f z = c) ∧
    (S.Finite → ∃ F : (Fin n → ℂ) → ℂ, Continuous F ∧ Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
        ∀ z ∈ S, F z = f z) := by
  intro n S f hf
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, hp, hpf⟩
    obtain ⟨c, rfl⟩ := const_of_no_zero n p hp
    exact ⟨c, fun z hz => by rw [← hpf z hz, MvPolynomial.eval_C]⟩
  · rintro ⟨c, hc⟩
    rcases S.eq_empty_or_nonempty with hS | ⟨z0, hz0⟩
    · refine ⟨MvPolynomial.C 1, fun z => by simp, fun z hz => ?_⟩
      rw [hS] at hz
      simp at hz
    · have hc0 : c ≠ 0 := by
        rw [← hc z0 hz0]
        exact hf z0 hz0
      exact ⟨MvPolynomial.C c, fun z => by simpa using hc0,
        fun z hz => by rw [MvPolynomial.eval_C, hc z hz]⟩
  · intro hS
    obtain ⟨G, hG, hval⟩ := interp n (fun z => Complex.log (f z)) hS.toFinset
    refine ⟨fun z => Complex.exp (G z), hG.cexp.continuous, hG.cexp,
      fun z => Complex.exp_ne_zero _, ?_⟩
    intro z hz
    show Complex.exp (G z) = f z
    rw [hval z (hS.mem_toFinset.mpr hz), Complex.exp_log (hf z hz)]

end OMA.MO414236

theorem OMA.solution : type_of% @OMA.S_mo_414236.main := by
  exact OMA.MO414236.main'
