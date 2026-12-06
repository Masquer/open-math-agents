import OMAStatements.S_oeis_a048669
import Mathlib

open OMA.S_oeis_a048669 in
theorem OMA.solution : type_of% @OMA.S_oeis_a048669.main := by
  classical
  have hex : ∀ n : {n : ℕ // 1 ≤ n}, ∃ L, HasCoprimeInEveryInterval n.1 L := by
    intro n
    refine ⟨n.1, fun i => ?_⟩
    have hn : (0 : ℤ) < (n.1 : ℤ) := by
      have := n.2
      omega
    have h0 := Int.emod_nonneg (1 - i) hn.ne'
    have h1 := Int.emod_lt_of_pos (1 - i) hn
    refine ⟨((1 - i) % (n.1 : ℤ)).toNat, ?_, ?_⟩
    · omega
    · rw [Int.toNat_of_nonneg h0]
      have e : i + (1 - i) % (n.1 : ℤ) = 1 - (n.1 : ℤ) * ((1 - i) / (n.1 : ℤ)) := by
        rw [Int.emod_def]
        ring
      rw [e]
      have hc : IsCoprime (1 - (n.1 : ℤ) * ((1 - i) / (n.1 : ℤ))) (n.1 : ℤ) :=
        ⟨1, (1 - i) / (n.1 : ℤ), by ring⟩
      have h3 := Int.isCoprime_iff_gcd_eq_one.mp hc
      rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at h3
      exact h3
  refine ⟨fun n => Nat.find (hex n), ?_, ?_⟩
  · intro n
    exact ⟨Nat.find_spec (hex n), fun m hm => Nat.find_min (hex n) hm⟩
  · intro g hg
    funext n
    obtain ⟨h1, h2⟩ := hg n
    apply le_antisymm
    · by_contra hlt
      push_neg at hlt
      exact h2 _ hlt (Nat.find_spec (hex n))
    · exact Nat.find_min' (hex n) h1
