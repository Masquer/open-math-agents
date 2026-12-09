import OMAStatements.S_mo_88967
import Mathlib

namespace OMA.MO88967

theorem alg_countable : {x : ℂ | IsAlgebraic ℤ x}.Countable := Algebraic.countable ℤ ℂ

theorem typeII_subset (a b : ℂ) (ha : Transcendental ℤ a) (hb0 : b ≠ 0) (hb : IsAlgebraic ℤ b)
    (hab : IsAlgebraic ℤ (a ^ b)) :
    a ∈ (fun t : ℂ × ℂ × ℤ =>
        Complex.exp ((Complex.log t.2.1 + 2 * (Real.pi : ℂ) * Complex.I * (t.2.2 : ℂ)) / t.1)) ''
      ({x : ℂ | IsAlgebraic ℤ x} ×ˢ ({x : ℂ | IsAlgebraic ℤ x} ×ˢ (Set.univ : Set ℤ))) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha isAlgebraic_zero
  have hc0 : a ^ b ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ha0]
    exact Complex.exp_ne_zero _
  have h1 : Complex.exp (Complex.log a * b) = Complex.exp (Complex.log (a ^ b)) := by
    rw [Complex.exp_log hc0, Complex.cpow_def_of_ne_zero ha0]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  refine ⟨(b, a ^ b, n), Set.mk_mem_prod hb (Set.mk_mem_prod hab (Set.mem_univ _)), ?_⟩
  show Complex.exp ((Complex.log (a ^ b) + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) / b) = a
  have h2 : (Complex.log (a ^ b) + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) / b = Complex.log a := by
    rw [div_eq_iff hb0, hn]
    ring
  rw [h2, Complex.exp_log ha0]

end OMA.MO88967

open OMA.S_mo_88967 OMA.MO88967 in
theorem OMA.solution : type_of% @OMA.S_mo_88967.main := by
  have hII : {a : ℂ | TypeII a}.Countable := by
    have hS : ({x : ℂ | IsAlgebraic ℤ x} ×ˢ ({x : ℂ | IsAlgebraic ℤ x} ×ˢ (Set.univ : Set ℤ))).Countable :=
      alg_countable.prod (alg_countable.prod (Set.countable_univ : (Set.univ : Set ℤ).Countable))
    refine (hS.image (fun t : ℂ × ℂ × ℤ =>
        Complex.exp ((Complex.log t.2.1 + 2 * (Real.pi : ℂ) * Complex.I * (t.2.2 : ℂ)) / t.1))).mono ?_
    intro a ha
    have ha' : Transcendental ℤ a ∧ ∃ b : ℂ, b ≠ 0 ∧ IsAlgebraic ℤ b ∧ IsAlgebraic ℤ (a ^ b) := ha
    obtain ⟨h1, b, hb0, hb, hab⟩ := ha'
    exact typeII_subset a b h1 hb0 hb hab
  have hnot : {a : ℂ | ¬ TypeI a} ⊆ {x : ℂ | IsAlgebraic ℤ x} ∪ {a : ℂ | TypeII a} := by
    intro a ha
    by_cases halg : IsAlgebraic ℤ a
    · exact Or.inl halg
    · right
      show Transcendental ℤ a ∧ ∃ b : ℂ, b ≠ 0 ∧ IsAlgebraic ℤ b ∧ IsAlgebraic ℤ (a ^ b)
      refine ⟨halg, ?_⟩
      by_contra hcon
      apply ha
      show Transcendental ℤ a ∧ ∀ b : ℂ, b ≠ 0 → IsAlgebraic ℤ b → Transcendental ℤ (a ^ b)
      refine ⟨halg, fun b hb0 hb hab => ?_⟩
      exact hcon ⟨b, hb0, hb, hab⟩
  have hnotc : {a : ℂ | ¬ TypeI a}.Countable := (alg_countable.union hII).mono hnot
  refine ⟨hII, ?_, hnotc.measure_zero _⟩
  intro hI
  have huniv : (Set.univ : Set ℂ).Countable := by
    refine (hI.union hnotc).mono ?_
    intro a _
    by_cases h : TypeI a
    · exact Or.inl h
    · exact Or.inr h
  exact not_countable_complex huniv
