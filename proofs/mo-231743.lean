import OMAStatements.S_mo_231743
import Mathlib

namespace OMA.MO231743

open OMA.S_mo_231743

open OMA.S_mo_231743

theorem main' : 
    ∀ (k V G : Type) [CommRing k] [AddCommGroup V] [Module k V] [Group G]
      (ρ : G → (V →ₗ[k] V)),
      (∀ v : V, ρ 1 v = v) →
      (∀ (S : V →ₗ[k] V), (∀ g : G, S.comp (ρ g) = (ρ g).comp S) →
        ∃ c : k, S = c • LinearMap.id) →
      (∀ v : V, (∀ g : G, ρ g v = v) → v = 0) →
      ∀ (m : ℕ) (T : (Fin m → V) →ₗ[k] (Fin m → V)),
        (∀ (g : Fin m → G) (x : Fin m → V) (i : Fin m),
          T (fun j => ρ (g j) (x j)) i = ρ (g i) (T x i)) →
        (∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → V) (i : Fin m),
          T (fun j => x (σ j)) i = T x (σ i)) →
        ∃ c : k, T = c • LinearMap.id
    := by
  intro k V G _ _ _ _ ρ h1 hS hfix m T hT hσ
  have hoff : ∀ (i j : Fin m), i ≠ j → ∀ v : V, T (Pi.single j v) i = 0 := by
    intro i j hij v
    apply hfix
    intro g
    have h := hT (fun l => if l = i then g else 1) (Pi.single j v) i
    have hx : (fun l => ρ (if l = i then g else 1) ((Pi.single j v : Fin m → V) l)) =
        Pi.single j v := by
      funext l
      by_cases hl : l = j
      · subst hl
        rw [if_neg (Ne.symm hij), h1]
      · rw [Pi.single_eq_of_ne hl, map_zero]
    rw [hx, if_pos rfl] at h
    exact h.symm
  have hdiag : ∀ i : Fin m, ∃ c : k, ∀ v : V, T (Pi.single i v) i = c • v := by
    intro i
    have hcomm : ∀ g : G,
        ((LinearMap.proj i).comp (T.comp (LinearMap.single k (fun _ : Fin m => V) i))).comp (ρ g) =
        (ρ g).comp ((LinearMap.proj i).comp (T.comp (LinearMap.single k (fun _ : Fin m => V) i))) := by
      intro g
      refine LinearMap.ext fun v => ?_
      show T (Pi.single i (ρ g v)) i = ρ g (T (Pi.single i v) i)
      have h := hT (fun _ => g) (Pi.single i v) i
      have hx : (fun l => ρ g ((Pi.single i v : Fin m → V) l)) = Pi.single i (ρ g v) := by
        funext l
        by_cases hl : l = i
        · subst hl
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, map_zero]
      rw [hx] at h
      exact h
    obtain ⟨c, hc⟩ := hS _ hcomm
    exact ⟨c, fun v => LinearMap.congr_fun hc v⟩
  obtain _ | n := m
  · exact ⟨0, LinearMap.ext fun x => funext fun i => i.elim0⟩
  · obtain ⟨c, hc⟩ := hdiag 0
    refine ⟨c, LinearMap.ext fun x => funext fun i => ?_⟩
    show T x i = c • x i
    have e0 : T (∑ j, Pi.single j (x j)) = ∑ j, T (Pi.single j (x j)) := map_sum T _ _
    rw [Finset.univ_sum_single] at e0
    have hsw : (fun j => (Pi.single (0 : Fin (n + 1)) (x i) : Fin (n + 1) → V) (Equiv.swap i 0 j)) =
        Pi.single i (x i) := by
      funext j
      rw [Pi.single_apply, Pi.single_apply]
      by_cases hj : j = i
      · rw [if_pos hj, hj, Equiv.swap_apply_left, if_pos rfl]
      · rw [if_neg hj, if_neg]
        intro h0
        exact hj ((Equiv.swap i 0).injective (h0.trans (Equiv.swap_apply_left i 0).symm))
    have h2 := hσ (Equiv.swap i 0) (Pi.single 0 (x i)) i
    rw [hsw, Equiv.swap_apply_left] at h2
    rw [e0, Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => hoff i j (Ne.symm hj) (x j))
      (fun h => absurd (Finset.mem_univ i) h), h2, hc]

end OMA.MO231743

theorem OMA.solution : type_of% @OMA.S_mo_231743.main := by
  exact OMA.MO231743.main'
