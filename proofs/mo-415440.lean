import OMAStatements.S_mo_415440
import Mathlib

namespace OMA.MO415440

open OMA.S_mo_415440

open OMA.S_mo_415440

theorem main' : 
    (∀ (P : Type*) [Group P],
        (commutator P = ⊤ ↔ Subsingleton (Abelianization P)) ∧
        (commutator P = ⊤ → ∀ (A : Type*) [CommGroup A] (φ : P →* A), φ = 1)) ∧
    (∀ {P G Q H : Type*} [Group P] [Group G] [Group Q] [Group H]
        (i : P →* G) (q : G →* Q),
        i.range = q.ker →
        ∀ (α : Q →* H), (α.comp q).comp i = 1) ∧
    (∀ {P G Q : Type*} [Group P] [Group G] [Group Q]
        (i : P →* G) (q : G →* Q),
        Function.Injective i → i.range = q.ker →
        Nonempty (P ≃* q.ker)) ∧
    (∀ {A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ : Type*}
        [Group A₁] [Group B₁] [Group C₁] [Group D₁] [Group E₁]
        [Group A₂] [Group B₂] [Group C₂] [Group D₂] [Group E₂]
        (f₁ : A₁ →* B₁) (g₁ : B₁ →* C₁) (h₁ : C₁ →* D₁) (k₁ : D₁ →* E₁)
        (f₂ : A₂ →* B₂) (g₂ : B₂ →* C₂) (h₂ : C₂ →* D₂) (k₂ : D₂ →* E₂)
        (α : A₁ →* A₂) (β : B₁ →* B₂) (γ : C₁ →* C₂) (δ : D₁ →* D₂) (ε : E₁ →* E₂),
        f₁.range = g₁.ker → g₁.range = h₁.ker → h₁.range = k₁.ker →
        f₂.range = g₂.ker → g₂.range = h₂.ker → h₂.range = k₂.ker →
        β.comp f₁ = f₂.comp α →
        γ.comp g₁ = g₂.comp β →
        δ.comp h₁ = h₂.comp γ →
        ε.comp k₁ = k₂.comp δ →
        Function.Surjective α →
        Function.Bijective β →
        Function.Bijective δ →
        Function.Injective ε →
        Function.Bijective γ)
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    refine ⟨⟨fun h => ?_, fun h => QuotientGroup.subgroup_eq_top_of_subsingleton (commutator P) h⟩,
      fun h A _ φ => ?_⟩
    · change Subsingleton (P ⧸ commutator P)
      rw [h]
      exact QuotientGroup.subsingleton_quotient_top
    · refine MonoidHom.ext fun x => ?_
      have hx : x ∈ φ.ker := Abelianization.commutator_subset_ker φ (by
        rw [h]
        exact Subgroup.mem_top x)
      exact (MonoidHom.mem_ker.mp hx).trans (MonoidHom.one_apply x).symm
  · intro P G Q H _ _ _ _ i q h α
    refine MonoidHom.ext fun x => ?_
    have hx : i x ∈ q.ker := by
      rw [← h]
      exact MonoidHom.mem_range.mpr ⟨x, rfl⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one,
      MonoidHom.one_apply]
  · intro P G Q _ _ _ i q hi h
    exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr h)⟩
  · intro A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ _ _ _ _ _ _ _ _ _ _ f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε e1 e2 e3 e4 e5 e6 c1 c2 c3 c4 hα hβ hδ hε
    have q1 : ∀ a, β (f₁ a) = f₂ (α a) := fun a => DFunLike.congr_fun c1 a
    have q2 : ∀ b, γ (g₁ b) = g₂ (β b) := fun b => DFunLike.congr_fun c2 b
    have q3 : ∀ c, δ (h₁ c) = h₂ (γ c) := fun c => DFunLike.congr_fun c3 c
    have q4 : ∀ d, ε (k₁ d) = k₂ (δ d) := fun d => DFunLike.congr_fun c4 d
    have hinj : Function.Injective γ := by
      refine (injective_iff_map_eq_one γ).mpr fun c hc => ?_
      have h1 : h₁ c = 1 := hδ.1 (by rw [q3, hc, map_one, map_one])
      have m1 : c ∈ g₁.range := by
        rw [e2]
        exact MonoidHom.mem_ker.mpr h1
      obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp m1
      have h2 : g₂ (β b) = 1 := by rw [← q2, hc]
      have m2 : β b ∈ f₂.range := by
        rw [e4]
        exact MonoidHom.mem_ker.mpr h2
      obtain ⟨a₂, ha₂⟩ := MonoidHom.mem_range.mp m2
      obtain ⟨a, rfl⟩ := hα a₂
      have h3 : b = f₁ a := hβ.1 (by rw [q1, ha₂])
      have m3 : f₁ a ∈ g₁.ker := by
        rw [← e1]
        exact MonoidHom.mem_range.mpr ⟨a, rfl⟩
      rw [h3]
      exact MonoidHom.mem_ker.mp m3
    have hsurj : Function.Surjective γ := by
      intro c₂
      obtain ⟨d, hd⟩ := hδ.2 (h₂ c₂)
      have m1 : h₂ c₂ ∈ k₂.ker := by
        rw [← e6]
        exact MonoidHom.mem_range.mpr ⟨c₂, rfl⟩
      have h1 : k₁ d = 1 := hε (by rw [q4, hd, MonoidHom.mem_ker.mp m1, map_one])
      have m2 : d ∈ h₁.range := by
        rw [e3]
        exact MonoidHom.mem_ker.mpr h1
      obtain ⟨c, rfl⟩ := MonoidHom.mem_range.mp m2
      have m3 : (γ c)⁻¹ * c₂ ∈ g₂.range := by
        rw [e5]
        refine MonoidHom.mem_ker.mpr ?_
        rw [map_mul, map_inv, ← q3, hd, inv_mul_cancel]
      obtain ⟨b₂, hb₂⟩ := MonoidHom.mem_range.mp m3
      obtain ⟨b, rfl⟩ := hβ.2 b₂
      refine ⟨c * g₁ b, ?_⟩
      rw [map_mul, q2, hb₂, mul_inv_cancel_left]
    exact ⟨hinj, hsurj⟩

end OMA.MO415440

theorem OMA.solution : type_of% @OMA.S_mo_415440.main := by
  exact OMA.MO415440.main'
