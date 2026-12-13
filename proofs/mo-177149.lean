import OMAStatements.S_mo_177149
import Mathlib

namespace OMA.MO177149

open OMA.S_mo_177149

open OMA.S_mo_177149

theorem k1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E →L[ℝ] E)
    (h : P.comp P = P) (h0 : P ≠ 0) : (1 : ℝ) ≤ ‖P‖ := by
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr h0
  have h1 : ‖P‖ ≤ ‖P‖ * ‖P‖ := by
    calc ‖P‖ = ‖P.comp P‖ := by rw [h]
      _ ≤ ‖P‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le P P
  by_contra hlt
  have hlt' : ‖P‖ < 1 := not_le.mp hlt
  nlinarith

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      (∀ (P : E →L[ℝ] E), P.comp P = P → P ≠ 0 → (1 : ℝ) ≤ ‖P‖) ∧
      (∀ (P : E →L[ℝ] E), P.comp P = P →
        let Q := ContinuousLinearMap.id ℝ E - P
        Q.comp Q = Q ∧ (P ≠ ContinuousLinearMap.id ℝ E → (1 : ℝ) ≤ ‖Q‖)) ∧
      (∀ (P : ℕ → (E →L[ℝ] E)) (B : ℝ),
        (∀ m, (P m).comp (P m) = P m) →
        (∃ m, P m ≠ 0) →
        (∀ m, ‖P m‖ ≤ B) →
        (1 : ℝ) ≤ B)
    := by
  intro E _ _
  refine ⟨fun P h h0 => k1 E P h h0, ?_, ?_⟩
  · intro P h
    have hQ : (ContinuousLinearMap.id ℝ E - P).comp (ContinuousLinearMap.id ℝ E - P)
        = ContinuousLinearMap.id ℝ E - P := by
      ext x
      have hx : P (P x) = P x := by
        have h5 := congrArg (fun T : E →L[ℝ] E => T x) h
        exact h5
      simp [hx]
    show (ContinuousLinearMap.id ℝ E - P).comp (ContinuousLinearMap.id ℝ E - P)
        = ContinuousLinearMap.id ℝ E - P ∧
      (P ≠ ContinuousLinearMap.id ℝ E → (1 : ℝ) ≤ ‖ContinuousLinearMap.id ℝ E - P‖)
    refine ⟨hQ, fun hne => k1 E _ hQ ?_⟩
    intro h0
    exact hne (sub_eq_zero.mp h0).symm
  · intro P B hP hex hB
    obtain ⟨m, hm⟩ := hex
    exact (k1 E (P m) (hP m) hm).trans (hB m)

end OMA.MO177149

theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  exact OMA.MO177149.main'
