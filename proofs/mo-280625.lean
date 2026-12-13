import OMAStatements.S_mo_280625
import Mathlib

namespace OMA.MO280625

open OMA.S_mo_280625

open OMA.S_mo_280625

theorem main' : 
    ∀ (G F : Type) [Group G] [CommRing F] (n : ℕ)
      (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ),
      ∃ A : Subalgebra F (Matrix (Fin n) (Fin n) F),
        (A : Set (Matrix (Fin n) (Fin n) F)) =
          {φ : Matrix (Fin n) (Fin n) F |
            ∀ g : G, (ρ g : Matrix (Fin n) (Fin n) F) * φ = φ * (ρ g : Matrix (Fin n) (Fin n) F)}
    := by
  intro G F _ _ n ρ
  refine ⟨Subalgebra.centralizer F (Set.range (fun g : G =>
    ((ρ g : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F))), ?_⟩
  ext φ
  simp
  constructor
  · intro h g
    exact h _ ⟨g, rfl⟩
  · rintro h _ ⟨g, rfl⟩
    exact h g

end OMA.MO280625

theorem OMA.solution : type_of% @OMA.S_mo_280625.main := by
  exact OMA.MO280625.main'
