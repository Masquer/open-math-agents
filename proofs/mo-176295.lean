import OMAStatements.S_mo_176295
import Mathlib

namespace OMA.MO176295

open OMA.S_mo_176295

open OMA.S_mo_176295

open OMA.S_mo_176295
theorem main' : 
    ∀ {E K : Type} [Field K] (t : E → E),
    (∀ a, t (t a) = a) → (∀ a, t a ≠ a) →
    (∀ x : K, ∀ a : E, (-x, t a) ≠ (x,a)) ∧
    (∀ a, ∃ p, down t p = a) ∧
    (∀ p q, down t p = down t q ↔ p = q ∨ flip t p = q) ∧
    (∃ x : K × K, x ≠ (0,0) ∧ prodQuad 0 x x = (0,0)) ∧
    (∀ s : K, 2 ≠ (0 : K) → s ≠ 0 →
      (∀ x y, sheets s (prodQuad (s*s) x y) =
        ((sheets s x).1 * (sheets s y).1, (sheets s x).2 * (sheets s y).2)) ∧
      (∀ y, ∃! x, sheets s x = y) ∧
      (∀ x, prodQuad (s*s) x x = (0,0) → x = (0,0)))
    := by
  intro E K _ t ht1 ht2
  have hinj : ∀ a b, t a = t b → a = b := by
    intro a b h
    rw [← ht1 a, ← ht1 b, h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x a h
    exact ht2 a (congrArg Prod.snd h)
  · intro a
    exact ⟨(false, a), by simp [down]⟩
  · rintro ⟨b, e⟩ ⟨c, f⟩
    cases b <;> cases c
    · simp [down, OMA.S_mo_176295.flip]
    · simp only [down, OMA.S_mo_176295.flip]
      simp
      exact ⟨fun h => by rw [h, ht1], fun h => by rw [← h, ht1]⟩
    · simp [down, OMA.S_mo_176295.flip]
    · simp only [down, OMA.S_mo_176295.flip]
      simp
      exact ⟨fun h => hinj _ _ h, fun h => by rw [h]⟩
  · refine ⟨(0, 1), fun h => one_ne_zero (congrArg Prod.snd h), ?_⟩
    simp [prodQuad]
  · intro s h2ne hs
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      exact Prod.ext (show x.1 * y.1 + s * s * x.2 * y.2 + s * (x.1 * y.2 + x.2 * y.1) = (x.1 + s * x.2) * (y.1 + s * y.2) by ring) (show x.1 * y.1 + s * s * x.2 * y.2 - s * (x.1 * y.2 + x.2 * y.1) = (x.1 - s * x.2) * (y.1 - s * y.2) by ring)
    · intro y
      refine ⟨((y.1 + y.2) / 2, (y.1 - y.2) / (2 * s)), ?_, ?_⟩
      · refine Prod.ext ?_ ?_
        · show (y.1 + y.2) / 2 + s * ((y.1 - y.2) / (2 * s)) = y.1
          field_simp
          ring
        · show (y.1 + y.2) / 2 - s * ((y.1 - y.2) / (2 * s)) = y.2
          field_simp
          ring
      · intro x hx
        have h1 : x.1 + s * x.2 = y.1 := congrArg Prod.fst hx
        have h2 : x.1 - s * x.2 = y.2 := congrArg Prod.snd hx
        refine Prod.ext ?_ ?_
        · show x.1 = (y.1 + y.2) / 2
          rw [← h1, ← h2]
          field_simp
          ring
        · show x.2 = (y.1 - y.2) / (2 * s)
          rw [← h1, ← h2]
          field_simp
          ring
    · intro x hx
      have h1 : x.1 * x.1 + s * s * x.2 * x.2 = 0 := congrArg Prod.fst hx
      have h2 : x.1 * x.2 + x.2 * x.1 = 0 := congrArg Prod.snd hx
      have h3 : x.1 * x.2 = 0 := by
        have h22 : (2 : K) * (x.1 * x.2) = 0 := by linear_combination h2
        exact (mul_eq_zero.mp h22).resolve_left h2ne
      rcases mul_eq_zero.mp h3 with h | h
      · have h4 : (s * x.2) * (s * x.2) = 0 := by linear_combination h1 - x.1 * h
        have h5 : s * x.2 = 0 := mul_self_eq_zero.mp h4
        exact Prod.ext h ((mul_eq_zero.mp h5).resolve_left hs)
      · have h4 : x.1 * x.1 = 0 := by linear_combination h1 - s * s * x.2 * h
        exact Prod.ext (mul_self_eq_zero.mp h4) h

end OMA.MO176295

theorem OMA.solution : type_of% @OMA.S_mo_176295.main := by
  exact OMA.MO176295.main'
