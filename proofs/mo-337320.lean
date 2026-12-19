import OMAStatements.S_mo_337320
import Mathlib

namespace OMA.MO337320

open OMA.S_mo_337320

open OMA.S_mo_337320

theorem main' : 
    (∀ (c b b' r r' : Nat → Nat), cellular c b r → cellular c b' r' →
      ∀ i, alt b (i+1) + alt b' i ≤ (c (i+1) : Int)) ∧
    (∀ (c b₂ b₃ r₂ r₃ : Nat → Nat), cellular c b₂ r₂ → cellular c b₃ r₃ →
      b₂ 0 = 1 → b₂ 1 = 0 → b₂ 2 = 1 → b₂ 3 = 1 →
      b₃ 0 = 1 → b₃ 1 = 0 → b₃ 2 = 0 → b₃ 3 = 1 →
      2 ≤ c 3)
    := by
  have L : ∀ (c b r : Nat → Nat), OMA.S_mo_337320.cellular c b r → ∀ n, OMA.S_mo_337320.alt c n = OMA.S_mo_337320.alt b n + (r (n + 1) : Int) := by
    intro c b r h n
    obtain ⟨h0, hc⟩ := h
    induction n with
    | zero =>
      have e : c 0 = b 0 + r 0 + r 1 := hc 0
      show (c 0 : Int) = (b 0 : Int) + (r 1 : Int)
      rw [e, h0]
      push_cast
      ring
    | succ k ih =>
      have e : c (k + 1) = b (k + 1) + r (k + 1) + r (k + 1 + 1) := hc (k + 1)
      show (c (k + 1) : Int) - OMA.S_mo_337320.alt c k = (b (k + 1) : Int) - OMA.S_mo_337320.alt b k + (r (k + 1 + 1) : Int)
      rw [ih, e]
      push_cast
      ring
  have P1 : ∀ (c b b' r r' : Nat → Nat), OMA.S_mo_337320.cellular c b r → OMA.S_mo_337320.cellular c b' r' → ∀ i, OMA.S_mo_337320.alt b (i + 1) + OMA.S_mo_337320.alt b' i ≤ (c (i + 1) : Int) := by
    intro c b b' r r' h h' i
    have e1 := L c b r h (i + 1)
    have e2 := L c b' r' h' i
    have e3 : OMA.S_mo_337320.alt c (i + 1) = (c (i + 1) : Int) - OMA.S_mo_337320.alt c i := rfl
    have n1 : (0 : Int) ≤ (r (i + 1 + 1) : Int) := Int.natCast_nonneg _
    have n2 : (0 : Int) ≤ (r' (i + 1) : Int) := Int.natCast_nonneg _
    linarith
  refine ⟨P1, ?_⟩
  intro c b2 b3 r2 r3 h2 h3 a0 a1 a2 a3 d0 d1 d2 d3
  have k := P1 c b3 b2 r3 r2 h3 h2 2
  have v2 : OMA.S_mo_337320.alt b2 2 = 2 := by
    show (b2 2 : Int) - ((b2 1 : Int) - (b2 0 : Int)) = 2
    rw [a0, a1, a2]
    norm_num
  have v3 : OMA.S_mo_337320.alt b3 (2 + 1) = 0 := by
    show (b3 3 : Int) - ((b3 2 : Int) - ((b3 1 : Int) - (b3 0 : Int))) = 0
    rw [d0, d1, d2, d3]
    norm_num
  have k2 : (2 : Int) ≤ (c (2 + 1) : Int) := by linarith
  exact_mod_cast k2

end OMA.MO337320

theorem OMA.solution : type_of% @OMA.S_mo_337320.main := by
  exact OMA.MO337320.main'
