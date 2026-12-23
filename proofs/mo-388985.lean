import OMAStatements.S_mo_388985
import Mathlib

namespace OMA.MO388985

open OMA.S_mo_388985

open OMA.S_mo_388985

theorem dd_zero (W : Set Pt) (hW : IsOpen W) (A : KForm 1) (hA : ContDiffOn ℝ 2 A W) :
    ∀ p ∈ W, extDerivWithin (extDerivWithin A W) W p = 0 := by
  intro p hp
  have hmem : p ∈ closure (interior W) := by
    rw [hW.interior_eq]
    exact subset_closure hp
  exact extDerivWithin_extDerivWithin_apply (hA.contDiffWithinAt hp)
    minSmoothness_of_isRCLikeNormedField.le hW.uniqueDiffOn hmem hp

theorem main' : 
    ∀ (W : Set Pt), IsOpen W →
    ∀ (hs : Pt → (Covec 2 ≃ₗ[ℝ] Covec 2)), LorentzStar W hs →
    ∀ (A V : KForm 1), ContDiffOn ℝ 2 A W → ContDiffOn ℝ 2 V W →
    ∀ (F : KForm 2) (Je Jm : KForm 3),
      DualPotentials W hs A V F → MaxwellWithSources W hs F Je Jm →
      (∀ p ∈ W, Je p = 0) ∧ (∀ p ∈ W, Jm p = 0)
    := by
  intro W hW hs hstar A V hA hV F Je Jm hdual hmax
  obtain ⟨hFA, hFV⟩ := hdual
  obtain ⟨hJm, hJe⟩ := hmax
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hJe p hp]
    have hEq : Set.EqOn (fun q => hs q (F q))
        (fun q => (-1 : ℝ) • extDerivWithin V W q) W := by
      intro q hq
      show hs q (F q) = (-1 : ℝ) • extDerivWithin V W q
      rw [hFV q hq, hstar q hq, neg_one_smul]
    rw [extDerivWithin_congr' hEq hp,
      extDerivWithin_fun_smul (-1 : ℝ) (extDerivWithin V W) (hW.uniqueDiffOn p hp),
      dd_zero W hW V hV p hp, smul_zero]
  · rw [← hJm p hp]
    have hEq : Set.EqOn F (extDerivWithin A W) W := fun q hq => hFA q hq
    rw [extDerivWithin_congr' hEq hp]
    exact dd_zero W hW A hA p hp

end OMA.MO388985

theorem OMA.solution : type_of% @OMA.S_mo_388985.main := by
  exact OMA.MO388985.main'
