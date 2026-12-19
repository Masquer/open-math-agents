import OMAStatements.S_mo_176680
import Mathlib

namespace OMA.MO176680

open OMA.S_mo_176680

open OMA.S_mo_176680

theorem main' : 
    ∀ n x : ℕ, (properCliqueColourings n x).card = x.descFactorial n
    := by
  intro n x
  have e : {c : Fin n → Fin x // ∀ i j : Fin n, i ≠ j → c i ≠ c j} ≃ (Fin n ↪ Fin x) :=
    { toFun := fun c => ⟨c.1, fun i j h => by
        by_contra hij
        exact c.2 i j hij h⟩
      invFun := fun f => ⟨f, fun i j hij h => hij (f.injective h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : (OMA.S_mo_176680.properCliqueColourings n x).card
      = Fintype.card {c : Fin n → Fin x // ∀ i j : Fin n, i ≠ j → c i ≠ c j} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

end OMA.MO176680

theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  exact OMA.MO176680.main'
