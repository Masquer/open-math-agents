import OMAStatements.S_mo_234713
import Mathlib

namespace OMA.MO234713

open OMA.S_mo_234713

open OMA.S_mo_234713

theorem main' : 
    ∀ (K : Type) [Field K] (p : Polynomial K),
    Multiset.card p.roots ≤ p.natDegree ∧
      (∀ s : Finset K, (∀ x ∈ s, p.eval x = 0) → p ≠ 0 → s.card ≤ p.natDegree)
    := by
  intro K _ p
  classical
  refine ⟨Polynomial.card_roots' p, fun s hs hp => ?_⟩
  have hsub : s ⊆ p.roots.toFinset := fun x hx => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hs x hx))
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))

end OMA.MO234713

theorem OMA.solution : type_of% @OMA.S_mo_234713.main := by
  exact OMA.MO234713.main'
