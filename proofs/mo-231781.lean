import OMAStatements.S_mo_231781
import Mathlib

namespace OMA.MO231781

open OMA.S_mo_231781

open OMA.S_mo_231781

theorem main' : 
    (∀ (T U V : Type) (shT : T ≃ T) (shU : U ≃ U) (tensor : T → U → V),
      (∀ t s, tensor (shT t) s = tensor t (shU s)) →
      ∀ s, shU s = s → (∃ t, shT t ≠ t) → ¬ Function.Injective (fun t => tensor t s)) ∧
    (∀ (T : Type) [PartialOrder T] (sh : T ≃o T) (t : T),
      t < sh t → StrictMono (fun n : ℤ => (sh ^ n) t))
    := by
  refine ⟨?_, ?_⟩
  · rintro T U V shT shU tensor h s hs ⟨t, ht⟩ hinj
    apply ht
    apply hinj
    show tensor (shT t) s = tensor t s
    rw [h, hs]
  · intro T _ sh t ht
    apply strictMono_int_of_lt_succ
    intro n
    show (sh ^ n) t < (sh ^ (n + 1)) t
    rw [zpow_add_one]
    exact (sh ^ n).strictMono ht

end OMA.MO231781

theorem OMA.solution : type_of% @OMA.S_mo_231781.main := by
  exact OMA.MO231781.main'
