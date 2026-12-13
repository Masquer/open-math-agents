import OMAStatements.S_mo_177534
import Mathlib

namespace OMA.MO177534

open OMA.S_mo_177534

open OMA.S_mo_177534

theorem main' : 
    ∀ {G k V : Type} [Group G] (N : Subgroup G) [N.Normal]
      [Field k] [AddCommGroup V] [Module k V] (ρ : G →* (V →ₗ[k] V)),
      (∀ W : Submodule k V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∃ v : V, v ≠ 0 ∧ ∀ n ∈ N, ρ n v = v) →
      (∀ n ∈ N, ∀ v : V, ρ n v = v) ∧
      (∃ ρbar : (G ⧸ N) →* (V →ₗ[k] V), ∀ g : G, ρbar (g : G ⧸ N) = ρ g)
    := by
  intro G k V _ N hN _ _ _ ρ hirr hex
  obtain ⟨v, hv0, hv⟩ := hex
  have hmul : ∀ (a b : G) (w : V), ρ (a * b) w = ρ a (ρ b w) := by
    intro a b w
    rw [map_mul]
    rfl
  obtain ⟨W, hWdef⟩ : ∃ W : Submodule k V, ∀ w : V, w ∈ W ↔ ∀ n ∈ N, ρ n w = w :=
    ⟨{ carrier := {w | ∀ n ∈ N, ρ n w = w}
       add_mem' := by
         intro a b ha hb n hn
         rw [map_add, ha n hn, hb n hn]
       zero_mem' := by
         intro n _
         exact map_zero _
       smul_mem' := by
         intro c a ha n hn
         rw [map_smul, ha n hn] }, fun w => Iff.rfl⟩
  have hW : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw
    rw [hWdef] at hw ⊢
    intro n hn
    have h1 : g⁻¹ * n * g ∈ N := by
      have h0 := hN.conj_mem n hn g⁻¹
      simpa using h0
    have h2 : n * g = g * (g⁻¹ * n * g) := by group
    rw [← hmul, h2, hmul, hw _ h1]
  have key : ∀ n ∈ N, ∀ w : V, ρ n w = w := by
    intro n hn w
    rcases hirr W hW with h | h
    · exfalso
      have hvW : v ∈ W := (hWdef v).mpr hv
      rw [h] at hvW
      exact hv0 ((Submodule.mem_bot k).mp hvW)
    · have hwW : w ∈ W := by
        rw [h]
        exact Submodule.mem_top
      exact (hWdef w).mp hwW n hn
  refine ⟨key, QuotientGroup.lift N ρ ?_, fun g => rfl⟩
  intro n hn
  rw [MonoidHom.mem_ker]
  ext w
  exact key n hn w

end OMA.MO177534

theorem OMA.solution : type_of% @OMA.S_mo_177534.main := by
  exact OMA.MO177534.main'
