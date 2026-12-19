import OMAStatements.S_mo_204298
import Mathlib

namespace OMA.MO204298

open OMA.S_mo_204298

open OMA.S_mo_204298

open OMA.S_mo_204298
theorem main' : 
    (∀ (G : Type) (m : G → G → G) (i U V : G → G),
      (∀ a b, m (m a b) (i b) = a) →
      (∀ a b, m (m a (i b)) b = a) →
      (∀ a, U (V a) = a) → (∀ a, V (U a) = a) →
      ∀ x y, undo m i U V (word m i U V x y) y = x ∧
        word m i U V (undo m i U V x y) y = x) ∧
    (∀ (A : Type) (add : A → A → A) (neg U V : A → A),
      (∀ a b, add (add a b) (neg b) = a) →
      (∀ a b, V (add a b) = add (V a) (V b)) →
      (∀ a, V (U a) = a) → ∀ x y, word add neg U V x y = x) ∧
    (∀ a, X (X a) = a ∧ it Y 4 a = a ∧ it (X ∘ Y) 5 a = a ∧
      Z (Zi a) = a ∧ Zi (Z a) = a ∧ it (comm X X) 3 a = a) ∧
    ¬ (∀ a, it (comm Z Zi) 3 a = a)
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G m i U V h1 h2 hUV hVU x y
    refine ⟨?_, ?_⟩
    · show V (m (U (m (m (V (m (U x) y)) (i (V y))) (V y))) (i y)) = x
      rw [h2, hUV, h1, hVU]
    · show m (V (m (U (V (m (U (m x (V y))) (i y)))) y)) (i (V y)) = x
      rw [hUV, h2, hVU, h1]
  · intro A add neg U V h1 hV hVU x y
    show add (V (add (U x) y)) (neg (V y)) = x
    rw [hV, hVU, h1]
  · decide
  · intro h
    exact absurd (h 1) (by decide +kernel)

end OMA.MO204298

theorem OMA.solution : type_of% @OMA.S_mo_204298.main := by
  exact OMA.MO204298.main'
