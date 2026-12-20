import OMAStatements.S_mo_317248
import Mathlib

namespace OMA.MO317248

open OMA.S_mo_317248

open OMA.S_mo_317248

open OMA.S_mo_317248
theorem main' : 
    (∀ {A B C L M N : Type} (u : A → C) (v : B → C)
      (s : L → N) (t : M → N) (a : A → L) (b : B → M) (c : C → N)
      (hu : ∀ x, s (a x) = c (u x)) (hv : ∀ y, t (b y) = c (v y)),
      Bij a → Bij b → (∀ x y, c x = c y → x=y) →
      Bij (restrict u v s t a b c hu hv)) ∧
    (∀ {A B C : Type} (u : A → C) (v : B → C),
      (Bij v → Bij (fun p : D u v => p.val.1)) ∧
      (Bij u → Bij (fun p : D u v => p.val.2))) ∧
    (∀ {G I : Type} (mul : G → G → G) (e : G), (∀ x, mul x e = x) → (∀ x, mul e x = x) →
      ∀ ρ σ : I → G,
      ((∃ f : G → G, f e = e ∧ (∀ x y, f (mul x y) = mul (f x) y) ∧
        (∀ i x, f (mul (ρ i) x) = mul (σ i) (f x))) ↔ ρ = σ))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C L M N u v s t a b c hu hv ha hb hc y
    obtain ⟨x1, hx1, hx1u⟩ := ha y.val.1
    obtain ⟨x2, hx2, hx2u⟩ := hb y.val.2
    have hxy : u x1 = v x2 := by
      apply hc
      rw [← hu, ← hv, hx1, hx2]
      exact y.property
    refine ⟨⟨(x1, x2), hxy⟩, ?_, ?_⟩
    · apply Subtype.ext
      exact Prod.ext hx1 hx2
    · intro p hp
      apply Subtype.ext
      have h1 : a p.val.1 = y.val.1 := congrArg (fun w : D s t => w.val.1) hp
      have h2 : b p.val.2 = y.val.2 := congrArg (fun w : D s t => w.val.2) hp
      exact Prod.ext (hx1u _ h1) (hx2u _ h2)
  · intro A B C u v
    refine ⟨?_, ?_⟩
    · intro hv x
      obtain ⟨y, hy, hyu⟩ := hv (u x)
      refine ⟨⟨(x, y), hy.symm⟩, rfl, ?_⟩
      intro p hp
      apply Subtype.ext
      have h1 : p.val.1 = x := hp
      refine Prod.ext h1 ?_
      apply hyu
      rw [← p.property, h1]
    · intro hu y
      obtain ⟨x, hx, hxu⟩ := hu (v y)
      refine ⟨⟨(x, y), hx⟩, rfl, ?_⟩
      intro p hp
      apply Subtype.ext
      have h2 : p.val.2 = y := hp
      refine Prod.ext ?_ h2
      apply hxu
      rw [p.property, h2]
  · intro G I mul e hr hl ρ σ
    constructor
    · rintro ⟨f, hfe, hfm, hfi⟩
      have hid : ∀ x, f x = x := by
        intro x
        have h1 := hfm e x
        rw [hl, hfe, hl] at h1
        exact h1
      funext i
      have h2 := hfi i e
      rw [hid, hid, hr, hr] at h2
      exact h2
    · rintro rfl
      exact ⟨fun x => x, rfl, fun x y => rfl, fun i x => rfl⟩

end OMA.MO317248

theorem OMA.solution : type_of% @OMA.S_mo_317248.main := by
  exact OMA.MO317248.main'
