import OMAStatements.S_mo_378574_c2
import Mathlib.Init

open OMA.S_mo_378574_c2

private theorem leading (n : Nat) (f g : Series)
    (h : ∀ i, i < n → f i = 0) : conv f g n = f n * g 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have ht : ∀ i, i < n → f i = 0 := fun i hi => h i (by omega)
    rw [conv, ih _ ht, h n (Nat.lt_succ_self n)]
    grind

theorem OMA.solution : type_of% @OMA.S_mo_378574_c2.main := by
  intro m F G H hzero hlead h
  have hm := h m
  rw [leading m F G hzero, leading m F (timesZ H) hzero, timesZ] at hm
  have hc : F m * (G 0 + (m : Rat)) = 0 := by grind
  have hz := (Rat.mul_eq_zero.mp hc).resolve_left hlead
  have hg : G 0 = -(m : Rat) := by grind
  refine ⟨hg, ?_⟩
  constructor
  · intro h0
    apply Rat.natCast_eq_zero_iff.mp
    grind
  · intro hm0
    rw [hm0] at hg
    grind
