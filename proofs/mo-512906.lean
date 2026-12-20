import OMAStatements.S_mo_512906
import Mathlib

namespace OMA.MO512906

open OMA.S_mo_512906

open OMA.S_mo_512906

theorem main' : 
    (∀ x y z : ℂ, x * y = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ∃! r : ℂ, r ≠ 0 ∧ ∃ p : Regular, p.val = (r * x, r * y, r * z)) ∧
    (∀ a b : ℤ, cocycle (classes a b) ∧ classes a b (left 0) = a ∧
      classes a b (right 0) = b) ∧
    (∀ f : Regular → ℤ, cocycle f → f = classes (f (left 0)) (f (right 0))) ∧
    ¬ ∃ g : Cone → ℤ, cocycle g ∧
      ∀ (p : Regular) (q : Cone), q.val = p.val → g q = classes 1 0 p
    := by
  have h01 : ∀ p : OMA.S_mo_512906.Regular, p.val.1 = 0 ∨ p.val.1 = 1 := by
    intro p
    rcases mul_eq_zero.mp p.property.1 with h | h
    · exact Or.inl h
    · right
      have h2 := p.property.2
      rw [h, add_zero] at h2
      exact h2
  have hconst : ∀ γ : unitInterval → OMA.S_mo_512906.Regular, Continuous γ → ∀ s t : unitInterval, (γ s).val.1 = 0 → (γ t).val.1 = 0 := by
    intro γ hγ s t hs
    by_contra ht
    have ht1 : (γ t).val.1 = 1 := (h01 (γ t)).resolve_left ht
    have hf : Continuous (fun u : unitInterval => ((γ u).val.1).re) :=
      Complex.continuous_re.comp (continuous_fst.comp (continuous_subtype_val.comp hγ))
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc ((γ s).val.1).re ((γ t).val.1).re := by
      rw [hs, ht1]
      norm_num
    obtain ⟨u, hu⟩ := intermediate_value_univ s t hf hmem
    have hu2 : ((γ u).val.1).re = 1 / 2 := hu
    rcases h01 (γ u) with h | h
    · rw [h] at hu2
      norm_num at hu2
    · rw [h] at hu2
      norm_num at hu2
  have hleft : Continuous OMA.S_mo_512906.left := by
    refine continuous_induced_rng.mpr ?_
    show Continuous fun z : ℂ => ((1 : ℂ), (0 : ℂ), z)
    fun_prop
  have hright : Continuous OMA.S_mo_512906.right := by
    refine continuous_induced_rng.mpr ?_
    show Continuous fun z : ℂ => ((0 : ℂ), (1 : ℂ), z)
    fun_prop
  have e0 : ∀ z : ℂ, (((0 : unitInterval) : ℝ) : ℂ) * z = 0 := by
    intro z
    simp
  have e1 : ∀ z : ℂ, (((1 : unitInterval) : ℝ) : ℂ) * z = z := by
    intro z
    simp
  have hL : ∀ f : OMA.S_mo_512906.Regular → ℤ, OMA.S_mo_512906.cocycle f → ∀ z : ℂ, f (OMA.S_mo_512906.left 0) = f (OMA.S_mo_512906.left z) := by
    intro f hf z
    have h : f (OMA.S_mo_512906.left ((((0 : unitInterval) : ℝ) : ℂ) * z)) = f (OMA.S_mo_512906.left ((((1 : unitInterval) : ℝ) : ℂ) * z)) :=
      hf (fun u : unitInterval => OMA.S_mo_512906.left (((u : ℝ) : ℂ) * z)) (hleft.comp (by fun_prop))
    rw [e0, e1] at h
    exact h
  have hR : ∀ f : OMA.S_mo_512906.Regular → ℤ, OMA.S_mo_512906.cocycle f → ∀ z : ℂ, f (OMA.S_mo_512906.right 0) = f (OMA.S_mo_512906.right z) := by
    intro f hf z
    have h : f (OMA.S_mo_512906.right ((((0 : unitInterval) : ℝ) : ℂ) * z)) = f (OMA.S_mo_512906.right ((((1 : unitInterval) : ℝ) : ℂ) * z)) :=
      hf (fun u : unitInterval => OMA.S_mo_512906.right (((u : ℝ) : ℂ) * z)) (hright.comp (by fun_prop))
    rw [e0, e1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hxy hne
    have hs : x + y ≠ 0 := by
      rcases mul_eq_zero.mp hxy with h | h
      · rcases hne with h2 | h2
        · exact absurd h h2
        · rw [h, zero_add]
          exact h2
      · rcases hne with h2 | h2
        · rw [h, add_zero]
          exact h2
        · exact absurd h h2
    refine ⟨(x + y)⁻¹, ⟨inv_ne_zero hs, ⟨⟨((x + y)⁻¹ * x, (x + y)⁻¹ * y, (x + y)⁻¹ * z), ?_, ?_⟩, rfl⟩⟩, ?_⟩
    · show (x + y)⁻¹ * x * ((x + y)⁻¹ * y) = 0
      have e : (x + y)⁻¹ * x * ((x + y)⁻¹ * y) = (x + y)⁻¹ * (x + y)⁻¹ * (x * y) := by ring
      rw [e, hxy, mul_zero]
    · show (x + y)⁻¹ * x + (x + y)⁻¹ * y = 1
      rw [← mul_add]
      exact inv_mul_cancel₀ hs
    · rintro r ⟨-, p, hp⟩
      have h1 := p.property.2
      rw [hp] at h1
      have h2 : r * (x + y) = 1 := by
        rw [mul_add]
        exact h1
      exact eq_inv_of_mul_eq_one_left h2
  · intro a b
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      simp only [OMA.S_mo_512906.classes]
      by_cases h : (γ 0).val.1 = 0
      · rw [if_pos h, if_pos (hconst γ hγ 0 1 h)]
      · have h1 : ¬ (γ 1).val.1 = 0 := fun h' => h (hconst γ hγ 1 0 h')
        rw [if_neg h, if_neg h1]
    · simp [OMA.S_mo_512906.classes, OMA.S_mo_512906.left]
    · simp [OMA.S_mo_512906.classes, OMA.S_mo_512906.right]
  · intro f hf
    funext p
    simp only [OMA.S_mo_512906.classes]
    rcases h01 p with h | h
    · rw [if_pos h]
      have e : p = OMA.S_mo_512906.right p.val.2.2 := by
        apply Subtype.ext
        have h2 := p.property.2
        rw [h, zero_add] at h2
        exact Prod.ext h (Prod.ext h2 rfl)
      rw [e]
      exact (hR f hf _).symm
    · have hne : ¬ p.val.1 = 0 := by
        rw [h]
        exact one_ne_zero
      rw [if_neg hne]
      have e : p = OMA.S_mo_512906.left p.val.2.2 := by
        apply Subtype.ext
        have h2 := p.property.1
        rw [h, one_mul] at h2
        exact Prod.ext h (Prod.ext h2 rfl)
      rw [e]
      exact (hL f hf _).symm
  · rintro ⟨g, hg, hgc⟩
    have k1 : ∀ w : ℂ, ((1 : ℂ) - w, (0 : ℂ), w) ≠ ((0 : ℂ), (0 : ℂ), (0 : ℂ)) := by
      intro w h
      have h1 : (1 : ℂ) - w = 0 := congrArg Prod.fst h
      have h2 : w = 0 := congrArg (fun q : ℂ × ℂ × ℂ => q.2.2) h
      rw [h2, sub_zero] at h1
      exact one_ne_zero h1
    have k2 : ∀ w : ℂ, ((0 : ℂ), w, (1 : ℂ) - w) ≠ ((0 : ℂ), (0 : ℂ), (0 : ℂ)) := by
      intro w h
      have h1 : w = 0 := congrArg (fun q : ℂ × ℂ × ℂ => q.2.1) h
      have h2 : (1 : ℂ) - w = 0 := congrArg (fun q : ℂ × ℂ × ℂ => q.2.2) h
      rw [h1, sub_zero] at h2
      exact one_ne_zero h2
    obtain ⟨γ₁, hγ₁⟩ : ∃ γ : unitInterval → OMA.S_mo_512906.Cone, ∀ u, (γ u).val = ((1 : ℂ) - ((u : ℝ) : ℂ), (0 : ℂ), ((u : ℝ) : ℂ)) :=
      ⟨fun u => ⟨((1 : ℂ) - ((u : ℝ) : ℂ), (0 : ℂ), ((u : ℝ) : ℂ)), ⟨mul_zero _, k1 _⟩⟩, fun u => rfl⟩
    obtain ⟨γ₂, hγ₂⟩ : ∃ γ : unitInterval → OMA.S_mo_512906.Cone, ∀ u, (γ u).val = ((0 : ℂ), ((u : ℝ) : ℂ), (1 : ℂ) - ((u : ℝ) : ℂ)) :=
      ⟨fun u => ⟨((0 : ℂ), ((u : ℝ) : ℂ), (1 : ℂ) - ((u : ℝ) : ℂ)), ⟨zero_mul _, k2 _⟩⟩, fun u => rfl⟩
    have c1 : Continuous γ₁ := by
      refine continuous_induced_rng.mpr ?_
      show Continuous fun u : unitInterval => (γ₁ u).val
      simp only [hγ₁]
      fun_prop
    have c2 : Continuous γ₂ := by
      refine continuous_induced_rng.mpr ?_
      show Continuous fun u : unitInterval => (γ₂ u).val
      simp only [hγ₂]
      fun_prop
    have a0 : (γ₁ 0).val = (OMA.S_mo_512906.left 0).val := by
      rw [hγ₁]
      simp [OMA.S_mo_512906.left]
    have a1 : (γ₁ 1).val = (γ₂ 0).val := by
      rw [hγ₁, hγ₂]
      simp
    have a2 : (γ₂ 1).val = (OMA.S_mo_512906.right 0).val := by
      rw [hγ₂]
      simp [OMA.S_mo_512906.right]
    have b0 := hgc (OMA.S_mo_512906.left 0) (γ₁ 0) a0
    have b2 := hgc (OMA.S_mo_512906.right 0) (γ₂ 1) a2
    have b1 : γ₁ 1 = γ₂ 0 := Subtype.ext a1
    have d1 := hg γ₁ c1
    have d2 := hg γ₂ c2
    rw [b1] at d1
    have fin : OMA.S_mo_512906.classes 1 0 (OMA.S_mo_512906.left 0) = OMA.S_mo_512906.classes 1 0 (OMA.S_mo_512906.right 0) := by
      rw [← b0, d1, d2, b2]
    simp [OMA.S_mo_512906.classes, OMA.S_mo_512906.left, OMA.S_mo_512906.right] at fin

end OMA.MO512906

theorem OMA.solution : type_of% @OMA.S_mo_512906.main := by
  exact OMA.MO512906.main'
