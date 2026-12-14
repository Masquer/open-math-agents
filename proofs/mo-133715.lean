import OMAStatements.S_mo_133715
import Mathlib

namespace OMA.MO133715

open OMA.S_mo_133715

open OMA.S_mo_133715

theorem main' : 
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] (A : Set C(X, ℂ)) (F : Set X) (x : X),
      IsClosed F →
      (∀ g ∈ A, ∀ z : X, ‖g z‖ ≤ sSup ((fun w => ‖g w‖) '' F)) →
      (∃ f ∈ A, f x = 1 ∧ ∀ y : X, y ≠ x → ‖f y‖ < 1) →
        x ∈ F
    := by
  rintro X _ _ A F x hF hbd ⟨f, hfA, hfx, hpeak⟩
  by_contra hxF
  have hlt : ∀ w ∈ F, ‖f w‖ < 1 := fun w hw => hpeak w (fun h => hxF (h ▸ hw))
  have h1 : (1 : ℝ) ≤ sSup ((fun w => ‖f w‖) '' F) := by
    have h0 := hbd f hfA x
    rwa [hfx, norm_one] at h0
  rcases F.eq_empty_or_nonempty with he | hne
  · rw [he, Set.image_empty, Real.sSup_empty] at h1
    linarith
  · have hcont : ContinuousOn (fun w => ‖f w‖) F :=
      (continuous_norm.comp f.continuous).continuousOn
    obtain ⟨w, hw, hmax⟩ := hF.isCompact.exists_isMaxOn hne hcont
    have h2 : sSup ((fun w => ‖f w‖) '' F) ≤ ‖f w‖ := by
      apply csSup_le (hne.image _)
      rintro _ ⟨z, hz, rfl⟩
      exact isMaxOn_iff.mp hmax z hz
    linarith [hlt w hw]

end OMA.MO133715

theorem OMA.solution : type_of% @OMA.S_mo_133715.main := by
  exact OMA.MO133715.main'
