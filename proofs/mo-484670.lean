import OMAStatements.S_mo_484670
import Mathlib

namespace OMA.MO484670

open OMA.S_mo_484670

open OMA.S_mo_484670

theorem main' : 
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.lapMatrix ℝ).transpose = G.lapMatrix ℝ ∧
      (∀ x : V → ℝ,
        dotProduct x ((G.lapMatrix ℝ).mulVec x) =
          (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) ∧
        0 ≤ dotProduct x ((G.lapMatrix ℝ).mulVec x)) ∧
      (G.lapMatrix ℝ).mulVec (fun _ => 1) = 0 ∧
      (∀ x : V → ℝ,
        (G.lapMatrix ℝ).mulVec x = 0 ↔ ∀ u v : V, G.Adj u v → x u = x v) ∧
      (G.Connected → ∀ x : V → ℝ,
        (G.lapMatrix ℝ).mulVec x = 0 ↔ ∃ c : ℝ, ∀ v : V, x v = c)
    := by
  intro V _ _ G _
  refine ⟨G.isSymm_lapMatrix ℝ, ?_, G.lapMatrix_mulVec_const_eq_zero, ?_, ?_⟩
  · intro x
    have h := G.lapMatrix_toLinearMap₂' (R := ℝ) x
    rw [Matrix.toLinearMap₂'_apply'] at h
    have hs : 0 ≤ ∑ u : V, ∑ v : V, (if G.Adj u v then (x u - x v) ^ 2 else 0) :=
      Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => by split_ifs <;> positivity))
    constructor
    · rw [h]
      ring
    · rw [h]
      exact div_nonneg hs (by norm_num)
  · intro x
    exact G.lapMatrix_mulVec_eq_zero_iff_forall_adj
  · intro hc x
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    constructor
    · intro h
      obtain ⟨v0⟩ := hc.nonempty
      exact ⟨x v0, fun v => h v v0 (hc.preconnected v v0)⟩
    · rintro ⟨c, hc'⟩ i j _
      rw [hc' i, hc' j]

end OMA.MO484670

theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  exact OMA.MO484670.main'
