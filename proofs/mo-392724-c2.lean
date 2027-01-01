import OMAStatements.S_mo_392724_c2
import Mathlib.Init

open OMA.S_mo_392724_c2

theorem OMA.solution : type_of% @OMA.S_mo_392724_c2.main := by
  intro V E D
  have hz (e : E) : D.arrow e (fun _ => false) = fun _ => false := by
    funext i
    have h := D.additive e (fun _ => false) (fun _ => false) i
    simpa using h
  constructor
  · intro F h
    refine ⟨fun e => h.2 e true, ?_⟩
    funext v x i
    cases x with
    | false =>
      have he := h.1 v false false i
      simpa [extend] using he.symm
    | true => simp [extend]
  · intro u h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v a b i
      unfold extend
      cases a <;> cases b <;> cases u v i <;> rfl
    · intro e a
      cases a with
      | false =>
        have he (v : V) : extend D u v false = fun _ => false := by
          funext i
          simp [extend]
        rw [he, he]
        exact hz e
      | true =>
        have he (v : V) : extend D u v true = u v := by
          funext i
          simp [extend]
        rw [he, he]
        exact h e
    · funext v i
      simp [extend]
