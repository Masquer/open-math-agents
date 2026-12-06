import OMAStatements.S_mo_381972
import Mathlib

open OMA.S_mo_381972 in
theorem OMA.solution : type_of% @OMA.S_mo_381972.main := by
  refine ⟨fun X x => rfl, fun X Y Z f g x => rfl,
    ⟨fun X Y => Equiv.prodSumDistrib ℕ X Y, ?_⟩, ?_, ?_⟩
  · rintro X Y X' Y' f g ⟨n, (x | y)⟩ <;> rfl
  · refine ⟨fun X Y => (show ℕ × (X × Y) ≃ ((ℕ × X) × Y) ⊕ (X × (ℕ × Y)) from
      { toFun := fun a => if a.1 % 2 = 0 then Sum.inl ((a.1 / 2, a.2.1), a.2.2)
          else Sum.inr (a.2.1, (a.1 / 2, a.2.2))
        invFun := fun b => Sum.elim (fun c => (2 * c.1.1, (c.1.2, c.2)))
          (fun c => (2 * c.2.1 + 1, (c.1, c.2.2))) b
        left_inv := by
          rintro ⟨n, x, y⟩
          dsimp only
          by_cases h : n % 2 = 0
          · rw [if_pos h]
            show (2 * (n / 2), (x, y)) = (n, (x, y))
            rw [show 2 * (n / 2) = n by omega]
          · rw [if_neg h]
            show (2 * (n / 2) + 1, (x, y)) = (n, (x, y))
            rw [show 2 * (n / 2) + 1 = n by omega]
        right_inv := by
          rintro (⟨⟨n, x⟩, y⟩ | ⟨x, n, y⟩)
          · show (if (2 * n) % 2 = 0 then Sum.inl (((2 * n) / 2, x), y)
              else Sum.inr (x, ((2 * n) / 2, y))) = Sum.inl ((n, x), y)
            rw [if_pos (show (2 * n) % 2 = 0 by omega), show 2 * n / 2 = n by omega]
          · show (if (2 * n + 1) % 2 = 0 then Sum.inl (((2 * n + 1) / 2, x), y)
              else Sum.inr (x, ((2 * n + 1) / 2, y))) = Sum.inr (x, (n, y))
            rw [if_neg (show ¬ (2 * n + 1) % 2 = 0 by omega),
              show (2 * n + 1) / 2 = n by omega] }), ?_⟩
    rintro X Y X' Y' f g ⟨n, x, y⟩
    show (if n % 2 = 0 then Sum.inl ((n / 2, f x), g y) else Sum.inr (f x, (n / 2, g y)))
      = Sum.map (Prod.map (dmap f) g) (Prod.map f (dmap g))
        (if n % 2 = 0 then Sum.inl ((n / 2, x), y) else Sum.inr (x, (n / 2, y)))
    split_ifs <;> rfl
  · intro h
    obtain ⟨f, -, -⟩ := h Empty
    exact (f ((0 : ℕ), PUnit.unit)).elim
