import OMAStatements.S_mo_102658
import Mathlib

namespace OMA.MO102658

open OMA.S_mo_102658

open OMA.S_mo_102658

theorem main' : 
    ∀ N q R n c : Nat, ∀ f : Nat → Nat,
    n ≤ 2^N → c ≤ total f n →
    (∀ i, i < n → Forest (R+1) (q*(N-q)) 1 (f i)) →
    c ≤ 2^N * (R+1)^(q*(N-q))
    := by
  intro N q R n c f hn hc hF
  have key : ∀ (m a k : Nat), OMA.S_mo_102658.Forest (R + 1) m a k → k ≤ a * (R + 1) ^ m := by
    intro m a k h
    induction h with
    | empty m => exact Nat.zero_le _
    | leaf m δ hδ => exact Nat.mul_pos hδ (pow_pos (Nat.succ_pos R) m)
    | split _ _ ih1 ih2 =>
      rw [Nat.add_mul]
      exact Nat.add_le_add ih1 ih2
    | cut hb _ ih => exact le_trans ih (le_trans (Nat.mul_le_mul_right _ hb) (le_of_eq (by ring)))
  have hX : ∀ i, i < n → f i ≤ (R + 1) ^ (q * (N - q)) := by
    intro i hi
    have h := key _ _ _ (hF i hi)
    rw [Nat.one_mul] at h
    exact h
  have tot : ∀ k, k ≤ n → OMA.S_mo_102658.total f k ≤ k * (R + 1) ^ (q * (N - q)) := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hX j (by omega)
      show OMA.S_mo_102658.total f j + f j ≤ (j + 1) * (R + 1) ^ (q * (N - q))
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add h1 h2
  exact le_trans hc (le_trans (tot n (le_refl n)) (Nat.mul_le_mul_right _ hn))

end OMA.MO102658

theorem OMA.solution : type_of% @OMA.S_mo_102658.main := by
  exact OMA.MO102658.main'
