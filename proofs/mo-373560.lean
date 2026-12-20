import OMAStatements.S_mo_373560
import Mathlib

namespace OMA.MO373560

open OMA.S_mo_373560

open OMA.S_mo_373560

open OMA.S_mo_373560
theorem main' : 
    ∀ (k : Type) [Field k] (r : ℕ → ℕ)
    (a : FreeTerm k (r 0) →ₗ[k] k)
    (d : ∀ n, FreeTerm k (r (n+1)) →ₗ[k] FreeTerm k (r n)),
    Function.Surjective a →
    LinearMap.range (d 0) = LinearMap.ker a →
    (∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) →
    ¬ Function.Injective a ∧ ∀ n, ¬ Function.Injective (d n)
    := by
  intro k _ r a d ha h0 hn
  have hdim : ∀ m : ℕ, Module.finrank k (FreeTerm k m) = m + m := by
    intro m
    show Module.finrank k ((Fin m → k) × (Fin m → k)) = m + m
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  have hka : Module.finrank k (LinearMap.ker a) + 1 = r 0 + r 0 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker a
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, Module.finrank_self, hdim] at h1
    omega
  have hodd : ∀ n, Module.finrank k (LinearMap.ker (d n)) % 2 = 1 := by
    intro n
    induction n with
    | zero =>
      have h1 := LinearMap.finrank_range_add_finrank_ker (d 0)
      rw [h0, hdim] at h1
      omega
    | succ m ih =>
      have h1 := LinearMap.finrank_range_add_finrank_ker (d (m + 1))
      rw [hn m, hdim] at h1
      omega
  refine ⟨?_, ?_⟩
  · intro hinj
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot] at hka
    omega
  · intro n hinj
    have ht := hodd n
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot] at ht
    omega

end OMA.MO373560

theorem OMA.solution : type_of% @OMA.S_mo_373560.main := by
  exact OMA.MO373560.main'
