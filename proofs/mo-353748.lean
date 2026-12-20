import OMAStatements.S_mo_353748
import Mathlib

namespace OMA.MO353748

open OMA.S_mo_353748

open OMA.S_mo_353748

open OMA.S_mo_353748
theorem main' : 
    (∀ x y : Int, ((x-y)%2 = 0 ↔ ∃ a b, angles a b = (x,y))) ∧
    angles 1 0 = (2,0) ∧ angles (-1) 2 = (0,2) ∧
    (∀ x y : Int, ∃ a b : Int, (-b,a+2*b) = (x,y) ∧
      ∀ i j : Int, (-j,i+2*j) = (x,y) → (i,j)=(a,b)) ∧
    (∀ {A B U V : Type} (ra : A → Bool) (rb : B → Bool)
      (sa : U → Bool) (sb : V → Bool)
      (ca : A → U) (cb : B → V),
      (∀ a, sa (ca a) = (ra a && ra a && ra a)) →
      (∀ b, sb (cb b) = (rb b && rb b && rb b)) →
      (∀ u, sa u = false) → (∀ v, sb v = false) →
      ¬ ∀ t : Bool, ∃ a b, (ra a ^^ rb b) = t)
    := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      refine ⟨(x - y) / 2, y, ?_⟩
      show (2 * ((x - y) / 2) + y, y) = (x, y)
      rw [Prod.mk.injEq]
      exact ⟨by omega, rfl⟩
    · rintro ⟨a, b, h⟩
      have h1 : (2 * a + b, b) = (x, y) := h
      rw [Prod.mk.injEq] at h1
      omega
  · intro x y
    refine ⟨y + 2 * x, -x, ?_, ?_⟩
    · rw [Prod.mk.injEq]
      exact ⟨by omega, by omega⟩
    · intro i j h
      rw [Prod.mk.injEq] at h
      rw [Prod.mk.injEq]
      exact ⟨by omega, by omega⟩
  · intro A B U V ra rb sa sb ca cb ha hb hsa hsb hall
    obtain ⟨a, b, hab⟩ := hall true
    have hra : ra a = false := by
      have h1 := ha a
      rw [hsa, Bool.and_self, Bool.and_self] at h1
      exact h1.symm
    have hrb : rb b = false := by
      have h1 := hb b
      rw [hsb, Bool.and_self, Bool.and_self] at h1
      exact h1.symm
    rw [hra, hrb] at hab
    exact absurd hab (by decide)

end OMA.MO353748

theorem OMA.solution : type_of% @OMA.S_mo_353748.main := by
  exact OMA.MO353748.main'
