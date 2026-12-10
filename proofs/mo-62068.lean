import OMAStatements.S_mo_62068
import Mathlib

namespace OMA.MO62068

open OMA.S_mo_62068

open OMA.S_mo_62068

theorem main' : ¬ (∃ add : VarFun → VarFun → VarFun,
      (∀ u v : VarFun, (add u v).a = min u.a v.a ∧ (add u v).b = max u.b v.b) ∧
      ∃ G : AddCommGroup VarFun, ∃ _ : (letI := G; Module ℝ VarFun),
        (letI := G; ∀ u v : VarFun, u + v = add u v)) := by
  rintro ⟨add, hadd, G, -, hG⟩
  let _ : AddCommGroup VarFun := G
  have key : ∀ u : VarFun, u.a = min u.a (0 : VarFun).a := by
    intro u
    have h2 := (hadd u 0).1
    have h3 : u + 0 = add u 0 := hG u 0
    rw [← h3, add_zero] at h2
    exact h2
  have h := key ⟨(0 : VarFun).a + 1, (0 : VarFun).a + 2, by linarith, fun _ => 0,
    ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩⟩
  have h5 := min_le_right ((0 : VarFun).a + 1) (0 : VarFun).a
  dsimp only at h
  linarith

end OMA.MO62068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62068.main) := by
  exact OMA.MO62068.main'
