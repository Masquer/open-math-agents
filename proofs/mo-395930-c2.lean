import OMAStatements.S_mo_395930_c2

open OMA.S_mo_395930_c2

private theorem renameND {Γ : List Formula} {A : Formula} (d : ND Γ A) :
    ∀ Δ, (∀ B ∈ Γ, B ∈ Δ) → ND Δ A := by
  induction d with
  | hyp h =>
    intro Δ f
    exact ND.hyp (f _ h)
  | arrI d ih =>
    intro Δ f
    apply ND.arrI
    apply ih
    intro B h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (f B h)
  | arrE d e ihd ihe =>
    intro Δ f
    exact ND.arrE (ihd Δ f) (ihe Δ f)

private theorem substND {Γ : List Formula} {A : Formula} (d : ND Γ A) :
    ∀ Δ, (∀ B ∈ Γ, ND Δ B) → ND Δ A := by
  induction d with
  | hyp h =>
    intro Δ f
    exact f _ h
  | arrI d ih =>
    intro Δ f
    apply ND.arrI
    apply ih
    intro B h
    rcases List.mem_cons.mp h with rfl | h
    · exact ND.hyp List.mem_cons_self
    · exact renameND (f B h) _ (fun C hc => List.mem_cons_of_mem _ hc)
  | arrE d e ihd ihe =>
    intro Δ f
    exact ND.arrE (ihd Δ f) (ihe Δ f)

private theorem lowerExtended {Γ : List Formula} {A : Formula}
    (d : Extended Γ A) : ND Γ A := by
  induction d with
  | base d => exact d
  | arrI d ih => exact ND.arrI ih
  | arrE d e ihd ihe => exact ND.arrE ihd ihe
  | cut d e ihd ihe =>
    apply substND ihe
    intro C h
    rcases List.mem_cons.mp h with rfl | h
    · exact ihd
    · exact ND.hyp h

theorem OMA.solution : type_of% @OMA.S_mo_395930_c2.main := by
  constructor
  · intro Γ Δ A d f
    exact substND d Δ f
  · intro Γ A
    exact ⟨lowerExtended, Extended.base⟩
