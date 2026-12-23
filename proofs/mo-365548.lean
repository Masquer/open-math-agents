import OMAStatements.S_mo_365548
import Mathlib

namespace OMA.MO365548

open OMA.S_mo_365548

open OMA.S_mo_365548

theorem main' : 
    ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (f g : B →+ B),
    ∀ a : A, (e.symm (f (g (e a)))) =
      (fun x => e.symm (f (e x))) ((fun x => e.symm (g (e x))) a)
    := by
  intro A B _ _ e f g a
  show e.symm (f (g (e a))) = e.symm (f (e (e.symm (g (e a)))))
  rw [AddEquiv.apply_symm_apply]

end OMA.MO365548

theorem OMA.solution : type_of% @OMA.S_mo_365548.main := by
  exact OMA.MO365548.main'
