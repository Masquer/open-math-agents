import OMAStatements.S_mo_294769
import Mathlib

namespace OMA.MO294769

open OMA.S_mo_294769

open OMA.S_mo_294769

open OMA.S_mo_294769
theorem main' : 
    ∀ {g : Int} {S M : Type} (C : S → Fibre g) (f : S → M)
    (point : Divs C) (family : Divs C → Prop)
    (closedS : (S → Prop) → Prop) (closedM : (M → Prop) → Prop),
    (∀ s, point s (C s).mark = 1 ∧ ∀ p, p ≠ (C s).mark → point s p = 0) →
    family (fun s => (C s).K) → family point →
    (∀ A B, family A → family B → ∀ a b : Int,
      family (fun s p => a*A s p + b*B s p)) →
    (∀ A, family A → closedS (sectionExists C A)) →
    (∀ T, closedS T → closedM (image f T)) →
    ∃ W : Nat → M → Prop, (∀ n, closedM (W n)) ∧
      ∀ x, (∃ n, W n x) ↔
        ∃ s, f s = x ∧ ∃ n : Nat, ∃ F, (C s).principal F ∧
          ∀ p, ((n:Int)+1) * ((C s).K p - (2*g-2)*point s p) = -F p
    := by
  intro g S M C f point family closedS closedM hpoint hK hpt hcomb hclS hclM
  have hnn : ∀ (P : Type) (H : P → Int), (∀ p, 0 ≤ H p) → ∀ l : List P, 0 ≤ total H l := by
    intro P H hH l
    induction l with
    | nil => exact le_refl 0
    | cons x xs ih =>
      show 0 ≤ H x + total H xs
      exact add_nonneg (hH x) ih
  have hzero : ∀ (P : Type) (H : P → Int), (∀ p, 0 ≤ H p) → ∀ l : List P, total H l = 0 → ∀ p, p ∈ l → H p = 0 := by
    intro P H hH l
    induction l with
    | nil =>
      intro _ p hp
      exact absurd hp List.not_mem_nil
    | cons x xs ih =>
      intro ht p hp
      have h1 : H x + total H xs = 0 := ht
      have h2 := hH x
      have h3 := hnn P H hH xs
      rcases List.mem_cons.mp hp with hpx | hp'
      · rw [hpx]
        omega
      · exact ih (by omega) p hp'
  have hlin : ∀ (P : Type) (H K F pt : P → Int) (c d : Int), (∀ p, H p = c * (K p - d * pt p) + F p) → ∀ l : List P, total H l = c * (total K l - d * total pt l) + total F l := by
    intro P H K F pt c d hH l
    induction l with
    | nil =>
      show (0 : Int) = c * (0 - d * 0) + 0
      ring
    | cons x xs ih =>
      show H x + total H xs = c * ((K x + total K xs) - d * (pt x + total pt xs)) + (F x + total F xs)
      rw [ih, hH x]
      ring
  have hpp : ∀ s p, point s p = (C s).pt p := by
    intro s p
    by_cases hp : p = (C s).mark
    · rw [hp, (hpoint s).1, (C s).ptMark]
    · rw [(hpoint s).2 p hp, (C s).ptOther p hp]
  refine ⟨fun n => image f (sectionExists C (fun s p => ((n:Int)+1) * (C s).K p + (-((n:Int)+1)*(2*g-2)) * point s p)), ?_, ?_⟩
  · intro n
    exact hclM _ (hclS _ (hcomb (fun s => (C s).K) point hK hpt ((n:Int)+1) (-((n:Int)+1)*(2*g-2))))
  · intro x
    constructor
    · rintro ⟨n, s, hs, F, hF, hpos⟩
      refine ⟨s, hs, n, F, hF, ?_⟩
      intro p
      obtain ⟨l, hpl, hlK, hlF, hlpt⟩ := (C s).degrees F hF p
      have hH : ∀ q, ((n:Int)+1) * (C s).K q + (-((n:Int)+1)*(2*g-2)) * point s q + F q = ((n:Int)+1) * ((C s).K q - (2*g-2) * (C s).pt q) + F q := by
        intro q
        rw [hpp s q]
        ring
      have ht := hlin (C s).P (fun q => ((n:Int)+1) * (C s).K q + (-((n:Int)+1)*(2*g-2)) * point s q + F q) (C s).K F (C s).pt ((n:Int)+1) (2*g-2) hH l
      rw [hlK, hlF, hlpt] at ht
      have ht0 : total (fun q => ((n:Int)+1) * (C s).K q + (-((n:Int)+1)*(2*g-2)) * point s q + F q) l = 0 := by
        rw [ht]
        ring
      have hz : ((n:Int)+1) * (C s).K p + (-((n:Int)+1)*(2*g-2)) * point s p + F p = 0 := hzero (C s).P (fun q => ((n:Int)+1) * (C s).K q + (-((n:Int)+1)*(2*g-2)) * point s q + F q) hpos l ht0 p hpl
      linear_combination hz
    · rintro ⟨s, hs, n, F, hF, heq⟩
      refine ⟨n, s, hs, F, hF, ?_⟩
      intro p
      have h0 : ((n:Int)+1) * (C s).K p + (-((n:Int)+1)*(2*g-2)) * point s p + F p = 0 := by linear_combination heq p
      exact le_of_eq h0.symm

end OMA.MO294769

theorem OMA.solution : type_of% @OMA.S_mo_294769.main := by
  exact OMA.MO294769.main'
