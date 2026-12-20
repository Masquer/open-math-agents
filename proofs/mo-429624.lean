import OMAStatements.S_mo_429624
import Mathlib

namespace OMA.MO429624

open OMA.S_mo_429624

open OMA.S_mo_429624

open OMA.S_mo_429624
theorem main' : 
    ∀ {C P D : Type} (a b : C), a ≠ b →
    ∀ (d₁ d₂ m : D → Nat), (∀ d, 0 < d₁ d + d₂ d) →
    ∀ (lies : D → X a b P → Prop) (cl : (X a b P → Prop) → X a b P → Prop),
      cl (exc a b) = exc a b →
    ∀ (regular : ((C × C) → (C × C)) → Prop),
    (∀ f, regular f → (∀ z, z ≠ (a,b) → z ≠ (b,a) → f z = z.swap) →
      ∀ z, z ≠ (a,b) → f z = z.swap) →
    let F := cl (fun x => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0)
    F = exc a b ∧ (∃ x, ¬ F x) ∧
    (∀ z : C × C, z ≠ (a,b) → z ≠ (b,a) →
      z.swap ≠ (a,b) ∧ z.swap ≠ (b,a) ∧ z.swap.swap = z) ∧
    ¬ ∃ f, regular f ∧ (∀ z, z ≠ (a,b) → f z ≠ (a,b)) ∧
      ∀ z, z ≠ (a,b) → z ≠ (b,a) → f z = z.swap
    := by
  intro C P D a b hab d₁ d₂ m hpos lies cl hcl regular hreg F
  have hset : (fun x : X a b P => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0) = exc a b := by
    funext x
    apply propext
    constructor
    · rintro ⟨d, hd, hdeg⟩
      cases d with
      | none => exact hd
      | some d =>
        exfalso
        have h1 := hpos d
        have h2 : 2 * (d₁ d : Int) + 2 * (d₂ d : Int) + (m d : Int) ≤ 0 := hdeg
        omega
    · intro hx
      exact ⟨none, hx, (show (-1 : Int) ≤ 0 by decide)⟩
  have hF : F = exc a b := by
    show cl (fun x => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0) = exc a b
    rw [hset, hcl]
  have hba : (b, a) ≠ (a, b) := fun h => hab (congrArg Prod.snd h)
  refine ⟨hF, ⟨Sum.inl ⟨(b, a), hba⟩, ?_⟩, ?_, ?_⟩
  · rw [hF]
    exact fun h => h
  · intro z hz1 hz2
    refine ⟨?_, ?_, Prod.swap_swap z⟩
    · intro h
      have h2 : z.swap.swap = (b, a) := by rw [h, Prod.swap_prod_mk]
      rw [Prod.swap_swap] at h2
      exact hz2 h2
    · intro h
      have h2 : z.swap.swap = (a, b) := by rw [h, Prod.swap_prod_mk]
      rw [Prod.swap_swap] at h2
      exact hz1 h2
  · rintro ⟨f, hf, hne, hsw⟩
    have h1 := hreg f hf hsw (b, a) hba
    exact hne (b, a) hba h1

end OMA.MO429624

theorem OMA.solution : type_of% @OMA.S_mo_429624.main := by
  exact OMA.MO429624.main'
