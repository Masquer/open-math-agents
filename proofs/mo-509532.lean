import OMAStatements.S_mo_509532
import Mathlib

namespace OMA.MO509532

open OMA.S_mo_509532

open OMA.S_mo_509532

theorem main' : 
    ∀ W : ℕ → Set ℕ, (∀ n : ℕ, (W n).Infinite) →
      ∃ I : Set ℕ, I.Infinite ∧ ∀ n : ℕ, ¬ (W n ⊆ I)
    := by
  intro W hW
  choose pick hp1 hp2 using fun n k => (hW n).exists_gt k
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a (n + 1) = pick n (a n) + 1 :=
    ⟨fun n => Nat.rec (motive := fun _ => ℕ) 0 (fun m am => pick m am + 1) n, fun _ => rfl⟩
  have hlt : ∀ n, a n < a (n + 1) := by
    intro n
    have := hp2 n (a n)
    have := ha n
    omega
  have hmono : StrictMono a := strictMono_nat_of_lt_succ hlt
  refine ⟨Set.range a, Set.infinite_range_of_injective hmono.injective, ?_⟩
  intro n hsub
  obtain ⟨m, hm⟩ := hsub (hp1 n (a n))
  have h2 := hp2 n (a n)
  have h3 := ha n
  rcases Nat.lt_or_ge n m with h | h
  · have h1 : a (n + 1) ≤ a m := hmono.monotone h
    omega
  · have h1 : a m ≤ a n := hmono.monotone h
    omega

end OMA.MO509532

theorem OMA.solution : type_of% @OMA.S_mo_509532.main := by
  exact OMA.MO509532.main'
