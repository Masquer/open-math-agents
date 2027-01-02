import OMAStatements.S_mo_39872_c2
import Mathlib

namespace W10_mo39872

open OMA.S_mo_39872_c2

variable {R : Type} [CommRing R] [IsDomain R]

theorem mul_prime_mem {p x : R} (hp : Prime p) (hx : x ∈ S R) : p * x ∈ S R := by
  obtain ⟨u, l, hl, rfl⟩ := hx
  refine ⟨u, p :: l, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with h | h
    · exact h ▸ hp
    · exact hl q h
  · rw [List.prod_cons]; ring

theorem divisor_closed (l : List R) (hl : ∀ p ∈ l, Prime p) :
    ∀ (u : Rˣ) (x y : R), x * y = u * l.prod → x ∈ S R := by
  induction l with
  | nil =>
    intro u x y h
    rw [List.prod_nil, mul_one] at h
    have hx : IsUnit x := isUnit_of_mul_isUnit_left (h ▸ u.isUnit)
    exact ⟨hx.unit, [], by simp, by simp⟩
  | cons p l ih =>
    intro u x y h
    have hp : Prime p := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, Prime q := fun q hq => hl q (List.mem_cons_of_mem p hq)
    have hp0 : p ≠ 0 := hp.ne_zero
    have hdvd : p ∣ x * y := ⟨u * l.prod, by rw [h, List.prod_cons]; ring⟩
    rcases hp.dvd_or_dvd hdvd with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · have h' : x' * y = u * l.prod := by
        apply mul_left_cancel₀ hp0
        rw [List.prod_cons] at h
        linear_combination h
      exact mul_prime_mem hp (ih hl' u x' y h')
    · have h' : x * y' = u * l.prod := by
        apply mul_left_cancel₀ hp0
        rw [List.prod_cons] at h
        linear_combination h
      exact ih hl' u x y' h'

theorem part1 (x y : R) (h : x * y ∈ S R) : x ∈ S R := by
  obtain ⟨u, l, hl, e⟩ := h
  exact divisor_closed l hl u x y e

theorem part2 (a : R) (ha : a ∉ S R) (s : R) (hs : s ∈ S R) : s ∉ Ideal.span {a} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  apply ha
  apply part1 a c
  rw [mul_comm, hc]
  exact hs

theorem part3 [IsPrincipalIdealRing R] (P : Ideal R) (hP : P.IsPrime)
    (hS : ∀ s ∈ S R, s ∉ P) : P = ⊥ := by
  obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal P).principal
  have hr' : P = Ideal.span {r} := by rw [hr]
  by_cases h0 : r = 0
  · rw [hr', h0, Ideal.span_singleton_eq_bot.mpr rfl]
  · exfalso
    have hprime : (Ideal.span {r}).IsPrime := hr' ▸ hP
    have hpr : Prime r := (Ideal.span_singleton_prime h0).mp hprime
    apply hS r ⟨1, [r], by simpa using hpr, by simp⟩
    rw [hr']
    exact Ideal.mem_span_singleton_self r

end W10_mo39872

theorem OMA.solution : type_of% @OMA.S_mo_39872_c2.main := by
  intro R _ _
  exact ⟨W10_mo39872.part1, W10_mo39872.part2, fun P hP hS => W10_mo39872.part3 P hP hS⟩
