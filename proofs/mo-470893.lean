import OMAStatements.S_mo_470893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    refine ⟨MonoidHom.mk' (fun g => ⟨Multiplicative.ofAdd (f g), g⟩) ?_, ⟨?_, ?_⟩, ?_⟩
    · intro g h
      refine SemidirectProduct.ext ?_ rfl
      show Multiplicative.ofAdd (f (g * h))
        = Multiplicative.ofAdd (f g) * α g (Multiplicative.ofAdd (f h))
      rw [hf g h]
      rfl
    · exact MonoidHom.ext (fun g => rfl)
    · intro g
      rfl
    · rintro s' ⟨h1, h2⟩
      refine MonoidHom.ext (fun g => SemidirectProduct.ext ?_ ?_)
      · show (s' g).left = Multiplicative.ofAdd (f g)
        rw [← h2 g]
        rfl
      · show (s' g).right = g
        exact DFunLike.congr_fun h1 g
  · rintro ⟨s, ⟨h1, h2⟩, -⟩ g h
    have hr : ∀ g, (s g).right = g := fun g => DFunLike.congr_fun h1 g
    have hl : ∀ g, (s g).left = Multiplicative.ofAdd (f g) := fun g => by
      rw [← h2 g]
      rfl
    have e := congrArg SemidirectProduct.left (s.map_mul g h)
    rw [SemidirectProduct.mul_left, hr, hl, hl, hl] at e
    exact congrArg Multiplicative.toAdd e
