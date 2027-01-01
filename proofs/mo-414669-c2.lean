import OMAStatements.S_mo_414669_c2
import Mathlib

namespace P414669
open OMA.S_mo_414669_c2

open Classical in
private noncomputable def nf (I : Type) (bot top : I) (A B : Type) :
    A ⊕ (A × I × B) ⊕ B → A ⊕ B ⊕ (A × Interior I bot top × B)
  | .inl a => .inl a
  | .inr (.inr b) => .inr (.inl b)
  | .inr (.inl (a, i, b)) =>
      if h : i = bot then .inl a else if h' : i = top then .inr (.inl b) else .inr (.inr (a, ⟨i, h, h'⟩, b))

private noncomputable def normal (I : Type) (bot top : I) (hne : bot ≠ top) (A B : Type) :
    FatJoin I bot top A B ≃ A ⊕ B ⊕ (A × Interior I bot top × B) where
  toFun := Quot.lift (nf I bot top A B) (by
    intro x y h
    cases h with
    | bot a b => simp [nf]
    | top a b => simp [nf, hne.symm])
  invFun
    | .inl a => Quot.mk _ (.inl a)
    | .inr (.inl b) => Quot.mk _ (.inr (.inr b))
    | .inr (.inr (a, i, b)) => Quot.mk _ (.inr (.inl (a, i.1, b)))
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk x =>
      rcases x with a | ⟨a, i, b⟩ | b
      · rfl
      · show _ = Quot.mk _ _
        simp only [nf]
        by_cases h : i = bot
        · subst h
          simp only [dif_pos]
          exact (Quot.sound (Rel.bot a b)).symm
        · by_cases h' : i = top
          · subst h'
            simp only [dif_neg h, dif_pos]
            exact (Quot.sound (Rel.top a b)).symm
          · simp only [dif_neg h, dif_neg h']
      · rfl
  right_inv := by
    rintro (a | b | ⟨a, i, b⟩)
    · rfl
    · rfl
    · show nf I bot top A B _ = _
      simp [nf, i.2.1, i.2.2]
      rfl

private def assocN (J A B C : Type) :
    (A ⊕ B ⊕ (A × J × B)) ⊕ C ⊕ ((A ⊕ B ⊕ (A × J × B)) × J × C) ≃
      A ⊕ (B ⊕ C ⊕ (B × J × C)) ⊕ (A × J × (B ⊕ C ⊕ (B × J × C))) where
  toFun
    | .inl (.inl a) => .inl a
    | .inl (.inr (.inl b)) => .inr (.inl (.inl b))
    | .inl (.inr (.inr (a, j, b))) => .inr (.inr (a, j, .inl b))
    | .inr (.inl c) => .inr (.inl (.inr (.inl c)))
    | .inr (.inr (.inl a, j, c)) => .inr (.inr (a, j, .inr (.inl c)))
    | .inr (.inr (.inr (.inl b), j, c)) => .inr (.inl (.inr (.inr (b, j, c))))
    | .inr (.inr (.inr (.inr (a, j, b)), k, c)) => .inr (.inr (a, j, .inr (.inr (b, k, c))))
  invFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl b)) => .inl (.inr (.inl b))
    | .inr (.inr (a, j, .inl b)) => .inl (.inr (.inr (a, j, b)))
    | .inr (.inl (.inr (.inl c))) => .inr (.inl c)
    | .inr (.inr (a, j, .inr (.inl c))) => .inr (.inr (.inl a, j, c))
    | .inr (.inl (.inr (.inr (b, j, c)))) => .inr (.inr (.inr (.inl b), j, c))
    | .inr (.inr (a, j, .inr (.inr (b, k, c)))) => .inr (.inr (.inr (.inr (a, j, b)), k, c))
  left_inv := by
    rintro ((a | b | ⟨a, j, b⟩) | c | ⟨a | b | ⟨a, j, b⟩, k, c⟩) <;> rfl
  right_inv := by
    rintro (a | (b | c | ⟨b, j, c⟩) | ⟨a, j, b | c | ⟨b, k, c⟩⟩) <;> rfl

end P414669

open P414669 OMA.S_mo_414669_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_414669_c2.main := by
  intro I bot top hne A B C
  set J := Interior I bot top
  have N := fun X Y => normal I bot top hne X Y
  refine ⟨⟨N A B⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · refine (N Empty A).trans ?_
    exact (Equiv.emptySum Empty _).trans ((Equiv.sumCongr (Equiv.refl A)
      (Equiv.equivEmpty (Empty × J × A))).trans (Equiv.sumEmpty A Empty))
  · refine (N A Empty).trans ?_
    exact (Equiv.sumCongr (Equiv.refl A) ((Equiv.sumCongr (Equiv.refl Empty)
      (Equiv.equivEmpty (A × J × Empty))).trans (Equiv.emptySum Empty Empty))).trans (Equiv.sumEmpty A Empty)
  · refine (N (FatJoin I bot top A B) C).trans ?_
    refine (Equiv.trans ?_ (assocN J A B C)).trans ?_
    · exact Equiv.sumCongr (N A B) (Equiv.sumCongr (Equiv.refl C)
        (Equiv.prodCongr (N A B) (Equiv.refl _)))
    · exact (Equiv.sumCongr (Equiv.refl A) (Equiv.sumCongr (N B C).symm
        (Equiv.prodCongr (Equiv.refl A) (Equiv.prodCongr (Equiv.refl J) (N B C).symm)))).trans (N A _).symm
