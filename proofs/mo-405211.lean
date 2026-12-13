import OMAStatements.S_mo_405211
import Mathlib

namespace OMA.MO405211

open OMA.S_mo_405211

open OMA.S_mo_405211

theorem main' : 
    (∀ (G A : Type) [Group G] [AddCommGroup A] (f : G → A) (t : G × G × G),
      d2 (d1 f) t = 0) ∧
    (∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A],
      (∀ f : G → A, Continuous f → Continuous (d1 f)) ∧
      (∀ c : G × G → A, Continuous c → Continuous (d2 c)))
    := by
  constructor
  · intro G A _ _ f t
    obtain ⟨a, b, c⟩ := t
    simp only [d2, d1, mul_assoc]
    abel
  · intro G A _ _ _ _ _ _
    constructor
    · intro f hf
      show Continuous (fun p : G × G => f p.2 - f (p.1 * p.2) + f p.1)
      fun_prop
    · intro c hc
      show Continuous (fun t : G × G × G => c (t.2.1, t.2.2) - c (t.1 * t.2.1, t.2.2)
        + c (t.1, t.2.1 * t.2.2) - c (t.1, t.2.1))
      fun_prop

end OMA.MO405211

theorem OMA.solution : type_of% @OMA.S_mo_405211.main := by
  exact OMA.MO405211.main'
