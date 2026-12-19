import OMAStatements.S_mo_478117
import Mathlib

namespace OMA.MO478117

open OMA.S_mo_478117

open OMA.S_mo_478117

open OMA.S_mo_478117
theorem main' : 
    ∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    (f : A →+ B) (g : B →+ C) (h : C →+ D)
    (tA : A →+ A) (tB : B →+ B) (tC : C →+ C) (tD : D →+ D)
    (lA : A →+ B) (lB : B →+ C) (lC : C →+ D),
    Function.Injective tC → Function.Injective tD →
    (∀ a, g (f a) = 0) → (∀ b, h (g b) = 0) →
    (∀ a, f (tA a) = tB (f a + lA a)) →
    (∀ b, g (tB b) = tC (g b + lB b)) →
    (∀ c, h (tC c) = tD (h c + lC c)) →
    (∀ a, (g + lB) ((f + lA) a) = 0) ∧
    (∀ b, (h + lC) ((g + lB) b) = 0) ∧
    (∀ a, f (tA a) ∈ tB.range) ∧ (∀ b, g (tB b) ∈ tC.range) ∧
    (∀ x, g x ∈ tC.range ↔ ∃! y, coneCycle g (h + lC) tC x y) ∧
    (∀ x y, coneCycle g (h + lC) tC x y →
      (coneBoundary f (g + lB) tB x y ↔ ∃ a, x - f a ∈ tB.range)) ∧
    (∀ x y x' y', coneCycle g (h + lC) tC x y → coneCycle g (h + lC) tC x' y' →
      (coneBoundary f (g + lB) tB (x-x') (y-y') ↔
        ∃ a, x - x' - f a ∈ tB.range))
    := by
  intro A B C D _ _ _ _ f g h tA tB tC tD lA lB lC htC htD h3 h4 h5 h6 h7
  have hinjC : ∀ c, tC c = 0 → c = 0 := fun c hc => htC (hc.trans (map_zero tC).symm)
  have hinjD : ∀ d, tD d = 0 → d = 0 := fun d hd => htD (hd.trans (map_zero tD).symm)
  have key : ∀ x y, coneCycle g (h + lC) tC x y → (coneBoundary f (g + lB) tB x y ↔ ∃ a, x - f a ∈ tB.range) := by
    rintro x y ⟨hy1, _⟩
    constructor
    · rintro ⟨a, b, hx, _⟩
      exact ⟨a, AddMonoidHom.mem_range.mpr ⟨b, by rw [hx]; abel⟩⟩
    · rintro ⟨a, hb⟩
      obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp hb
      have hx : x = f a + tB b := by rw [hb]; abel
      refine ⟨a, b, hx, ?_⟩
      have hgx : g x = g (tB b) := by rw [hx, map_add, h3, zero_add]
      have e1 : tC ((g + lB) b + y) = 0 := by
        show tC ((g b + lB b) + y) = 0
        rw [map_add, ← h6, ← hgx]
        exact hy1
      exact eq_neg_of_add_eq_zero_right (hinjC _ e1)
  refine ⟨?_, ?_, ?_, ?_, ?_, key, ?_⟩
  · intro a
    apply hinjC
    show tC (g ((f + lA) a) + lB ((f + lA) a)) = 0
    rw [← h6]
    show g (tB (f a + lA a)) = 0
    rw [← h5, h3]
  · intro b
    apply hinjD
    show tD (h ((g + lB) b) + lC ((g + lB) b)) = 0
    rw [← h7]
    show h (tC (g b + lB b)) = 0
    rw [← h6, h4]
  · exact fun a => AddMonoidHom.mem_range.mpr ⟨f a + lA a, (h5 a).symm⟩
  · exact fun b => AddMonoidHom.mem_range.mpr ⟨g b + lB b, (h6 b).symm⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := AddMonoidHom.mem_range.mp hx
      have hc0 : (h + lC) c = 0 := by
        apply hinjD
        show tD (h c + lC c) = 0
        rw [← h7, hc, h4]
      refine ⟨-c, ⟨?_, ?_⟩, ?_⟩
      · show g x + tC (-c) = 0
        rw [map_neg, hc]
        exact add_neg_cancel _
      · show (h + lC) (-c) = 0
        rw [map_neg, hc0, neg_zero]
      · rintro y ⟨hy1, _⟩
        apply htC
        rw [map_neg, hc]
        exact eq_neg_of_add_eq_zero_right hy1
    · rintro ⟨y, ⟨hy1, _⟩, _⟩
      exact AddMonoidHom.mem_range.mpr ⟨-y, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hy1).symm⟩
  · intro x y x' y' h1 h2
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    have hc : coneCycle g (h + lC) tC (x - x') (y - y') := by
      refine ⟨?_, ?_⟩
      · show g (x - x') + tC (y - y') = 0
        rw [map_sub, map_sub, show g x - g x' + (tC y - tC y') = (g x + tC y) - (g x' + tC y') by abel, a1, b1, sub_zero]
      · show (h + lC) (y - y') = 0
        rw [map_sub, a2, b2, sub_zero]
    exact key _ _ hc

end OMA.MO478117

theorem OMA.solution : type_of% @OMA.S_mo_478117.main := by
  exact OMA.MO478117.main'
