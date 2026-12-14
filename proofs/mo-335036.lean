import OMAStatements.S_mo_335036
import Mathlib

namespace OMA.MO335036

open OMA.S_mo_335036

open OMA.S_mo_335036

theorem main' : 
    ∀ (G : Type) [AddCommGroup G],
      IsClosed (charSet G) ∧
      IsCompact (charSet G) ∧
      CompactSpace (charSet G) ∧
      T2Space (charSet G)
    := by
  intro G _
  have hset : charSet G = {f : G → Circle | f 0 = 1} ∩
      ⋂ x : G, ⋂ y : G, {f : G → Circle | f (x + y) = f x * f y} := by
    ext f
    constructor
    · rintro ⟨h0, hm⟩
      exact ⟨h0, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun y => hm x y⟩
    · rintro ⟨h0, hm⟩
      show f 0 = 1 ∧ ∀ x y : G, f (x + y) = f x * f y
      exact ⟨h0, fun x y => Set.mem_iInter.mp (Set.mem_iInter.mp hm x) y⟩
  have hclosed : IsClosed (charSet G) := by
    rw [hset]
    apply IsClosed.inter
    · exact isClosed_eq (continuous_apply 0) continuous_const
    · apply isClosed_iInter
      intro x
      apply isClosed_iInter
      intro y
      exact isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).mul (continuous_apply y))
  have hcomp : IsCompact (charSet G) := hclosed.isCompact
  exact ⟨hclosed, hcomp, isCompact_iff_compactSpace.mp hcomp, inferInstance⟩

end OMA.MO335036

theorem OMA.solution : type_of% @OMA.S_mo_335036.main := by
  exact OMA.MO335036.main'
