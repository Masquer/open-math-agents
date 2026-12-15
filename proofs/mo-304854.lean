import OMAStatements.S_mo_304854
import Mathlib

namespace OMA.MO304854

open OMA.S_mo_304854

open OMA.S_mo_304854

theorem main' : 
    (∀ {I' I J' J : Type} [LinearOrder I'] [LinearOrder I] [LinearOrder J'] [LinearOrder J]
      (A : I → Set ℕ) (B : J → Set ℕ) (f : I' ↪o I) (g : J' ↪o J),
      (∀ i : I, ∃ i' : I', i ≤ f i') →
      (∀ j : J, ∃ j' : J', j ≤ g j') →
      IsPreGap A B →
        IsPreGap (A ∘ f) (B ∘ g) ∧ (IsSeparated A B ↔ IsSeparated (A ∘ f) (B ∘ g))) ∧
    (∀ {I₀ I J : Type} [LinearOrder I₀] [LinearOrder I] [LinearOrder J],
      Nonempty (I₀ ↪o I) →
      (¬ ∃ (A : I₀ → Set ℕ) (B : J → Set ℕ), IsPreGap A B) →
        (¬ ∃ (A : I → Set ℕ) (B : J → Set ℕ), IsPreGap A B) ∧
          ∀ (A : I → Set ℕ) (B : J → Set ℕ), IsPreGap A B → IsSeparated A B)
    := by
  have trans : ∀ {A B C : Set ℕ}, OMA.S_mo_304854.AlmostSubset A B →
      OMA.S_mo_304854.AlmostSubset B C → OMA.S_mo_304854.AlmostSubset A C := by
    intro A B C h1 h2
    exact (Set.Finite.union h1 h2).subset fun x hx => by
      by_cases hB : x ∈ B
      · exact Or.inr ⟨hB, hx.2⟩
      · exact Or.inl ⟨hx.1, hB⟩
  constructor
  · intro I' I J' J _ _ _ _ A B f g hf hg hgap
    obtain ⟨hA, hB, hAB⟩ := hgap
    have sepI : ∀ (C : Set ℕ), (∀ i' : I', OMA.S_mo_304854.AlmostSubset (A (f i')) C) →
        ∀ i : I, OMA.S_mo_304854.AlmostSubset (A i) C := by
      intro C h1 i
      obtain ⟨i', hi'⟩ := hf i
      rcases hi'.lt_or_eq with h | h
      · exact trans (hA _ _ h).1 (h1 i')
      · rw [h]
        exact h1 i'
    have sepJ : ∀ (C : Set ℕ), (∀ j' : J', OMA.S_mo_304854.AlmostSubset C (B (g j'))) →
        ∀ j : J, OMA.S_mo_304854.AlmostSubset C (B j) := by
      intro C h2 j
      obtain ⟨j', hj'⟩ := hg j
      rcases hj'.lt_or_eq with h | h
      · exact trans (h2 j') (hB _ _ h).1
      · rw [h]
        exact h2 j'
    refine ⟨And.intro (fun i₁ i₂ h => hA _ _ (f.lt_iff_lt.mpr h))
      (And.intro (fun j₁ j₂ h => hB _ _ (g.lt_iff_lt.mpr h)) (fun i j => hAB _ _)), ?_, ?_⟩
    · rintro ⟨C, h1, h2⟩
      exact Exists.intro C (And.intro (fun i => h1 _) (fun j => h2 _))
    · rintro ⟨C, h1, h2⟩
      exact Exists.intro C (And.intro (sepI C h1) (sepJ C h2))
  · intro I₀ I J _ _ _ he hno
    obtain ⟨e⟩ := he
    have hno' : ¬ ∃ (A : I → Set ℕ) (B : J → Set ℕ), OMA.S_mo_304854.IsPreGap A B := by
      rintro ⟨A, B, hA, hB, hAB⟩
      exact hno ⟨A ∘ e, B, And.intro (fun i₁ i₂ h => hA _ _ (e.lt_iff_lt.mpr h))
        (And.intro hB (fun i j => hAB _ _))⟩
    exact ⟨hno', fun A B h => (hno' ⟨A, B, h⟩).elim⟩

end OMA.MO304854

theorem OMA.solution : type_of% @OMA.S_mo_304854.main := by
  exact OMA.MO304854.main'
