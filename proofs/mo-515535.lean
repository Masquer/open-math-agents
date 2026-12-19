import OMAStatements.S_mo_515535
import Mathlib

namespace OMA.MO515535

open OMA.S_mo_515535

open OMA.S_mo_515535

open OMA.S_mo_515535
theorem main' : 
    (∀ {X Y : Type} (a : X → X) (b : Y → Y) (f : Y → X),
      Function.Involutive a → Function.Involutive b → (∀ y, f (b y) = a (f y)) →
      ((∀ y, a (f y) = f y → b y = y) ↔
        ∀ {Z : Type} (d : Z → Z) (g : Z → X), Function.Involutive d →
          (∀ z, g (d z) = a (g z)) → covers a b d f g ∧ separates b d f g)) ∧
    Function.Involutive (@bar ℂ _ _) ∧
    (∀ u, restrictReal (bar u) = bar (restrictReal u)) ∧
    ¬ separates bar bar restrictReal restrictReal
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y a b f _ hb hf
    constructor
    · intro hfix Z d g _ hg
      refine ⟨?_, ?_⟩
      · intro y z hs
        rcases hs with h | h
        · exact ⟨y, z, Or.inl rfl, Or.inl rfl, h.symm⟩
        · exact ⟨b y, z, Or.inr rfl, Or.inl rfl, by rw [hf, h]⟩
      · intro y z y' z' h1 h2 hy hz
        rcases hy with hy | hy <;> rcases hz with hz | hz
        · exact Or.inl ⟨hy, hz⟩
        · right
          have hby : b y = y := by
            apply hfix
            rw [h1, ← hg, ← hz, ← h2, hy, h1]
          exact ⟨by rw [hy, hby], hz⟩
        · left
          have hby : b y = y := by
            apply hfix
            rw [← hf, ← hy, h2, hz, h1]
          exact ⟨by rw [hy, hby], hz⟩
        · exact Or.inr ⟨hy, hz⟩
    · intro h y hy
      have hsep := (@h Y b f hb hf).2
      have h1 := hsep y y (b y) y rfl (by rw [hf, hy]) (Or.inr rfl) (Or.inl rfl)
      rcases h1 with ⟨h2, _⟩ | ⟨_, h2⟩
      · exact h2
      · exact h2.symm
  · intro u
    refine AlgHom.ext fun x => ?_
    show (starRingEnd ℂ) ((starRingEnd ℂ) (u x)) = u x
    exact Complex.conj_conj (u x)
  · intro u
    exact AlgHom.ext fun x => rfl
  · intro hsep
    have hsub : ∀ v w : ℂ →ₐ[ℝ] ℂ, restrictReal v = restrictReal w := by
      intro v w
      refine AlgHom.ext fun r => ?_
      show v (algebraMap ℝ ℂ r) = w (algebraMap ℝ ℂ r)
      rw [AlgHom.commutes, AlgHom.commutes]
    have h := hsep (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (bar (AlgHom.id ℝ ℂ)) (hsub _ _) (hsub _ _) (Or.inl rfl) (Or.inr rfl)
    have hne : bar (AlgHom.id ℝ ℂ) ≠ AlgHom.id ℝ ℂ := by
      intro heq
      have h1 : (starRingEnd ℂ) Complex.I = Complex.I := AlgHom.congr_fun heq Complex.I
      rw [Complex.conj_I] at h1
      have h2 := congrArg Complex.im h1
      norm_num at h2
    rcases h with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact hne h2
    · exact hne h2.symm

end OMA.MO515535

theorem OMA.solution : type_of% @OMA.S_mo_515535.main := by
  exact OMA.MO515535.main'
