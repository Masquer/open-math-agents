import OMAStatements.S_mo_295303
import Mathlib

namespace OMA.MO295303

open OMA.S_mo_295303

open OMA.S_mo_295303

theorem nocompl (p : ℕ) [Fact p.Prime] :
    ¬ ∃ K : Ideal ℤ_[p], IsCompl (Ideal.span {(p : ℤ_[p])}) K := by
  rintro ⟨K, hK⟩
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hKbot : K = ⊥ := by
    rw [eq_bot_iff]
    intro k hk
    have h1 : (p : ℤ_[p]) * k ∈ Ideal.span {(p : ℤ_[p])} ⊓ K :=
      ⟨Ideal.mul_mem_right k _ (Ideal.subset_span rfl), K.mul_mem_left _ hk⟩
    rw [hK.inf_eq_bot] at h1
    have h2 : (p : ℤ_[p]) * k = 0 := Ideal.mem_bot.mp h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hp0
    · rw [h3]
      exact Submodule.zero_mem _
  rw [hKbot] at hK
  have htop : Ideal.span {(p : ℤ_[p])} = ⊤ := by
    have h4 := hK.sup_eq_top
    rw [sup_bot_eq] at h4
    exact h4
  rw [Ideal.span_singleton_eq_top] at htop
  exact PadicInt.p_nonunit htop

theorem main' : 
    ∀ (p : ℕ) [Fact p.Prime],
      (¬ ∃ K : Ideal ℤ_[p], IsCompl (Ideal.span {(p : ℤ_[p])}) K) ∧
      ¬ IsSemisimpleModule ℤ_[p] ℤ_[p]
    := by
  intro p _
  refine ⟨nocompl p, fun hss => ?_⟩
  obtain ⟨K, hK⟩ := exists_isCompl (Ideal.span {(p : ℤ_[p])})
  exact nocompl p ⟨K, hK⟩

end OMA.MO295303

theorem OMA.solution : type_of% @OMA.S_mo_295303.main := by
  exact OMA.MO295303.main'
