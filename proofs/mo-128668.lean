import OMAStatements.S_mo_128668
import Mathlib

namespace OMA.MO128668

open OMA.S_mo_128668

open OMA.S_mo_128668

theorem main' : 
    ∀ a b d p q : Int, 0 < a → 0 < b → 0 < d → a*p+b*q = 1 →
    (∀ x y, sat (d*a) (d*b) x y ↔ 0 ≤ a*x+b*y) ∧
    (∀ x y : Int, p*(a*x+b*y)-b*(p*y-q*x) = x ∧
      q*(a*x+b*y)+a*(p*y-q*x) = y) ∧
    (∀ u v : Int, a*(p*u-b*v)+b*(q*u+a*v) = u ∧
      p*(q*u+a*v)-q*(p*u-b*v) = v) ∧
    (a*(-(d*b))+b*(d*a) = 0 ∧ p*(d*a)-q*(-(d*b)) = d)
    := by
  intro a b d p q ha hb hd h
  refine ⟨fun x y => ⟨?_, fun hs => ?_⟩, fun x y => ⟨?_, ?_⟩, fun u v => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨k, hk, j, h1, h2⟩
    have g1 : 0 ≤ a * (k * x + d * b * j) := mul_nonneg ha.le h1
    have g2 : 0 ≤ b * (k * y - d * a * j) := mul_nonneg hb.le h2
    have g3 : k * (a * x + b * y) = a * (k * x + d * b * j) + b * (k * y - d * a * j) := by ring
    have g4 : 0 ≤ k * (a * x + b * y) := by linarith
    exact (mul_nonneg_iff_of_pos_left hk).mp g4
  · show ∃ k : Int, 0 < k ∧ ∃ j : Int, 0 ≤ k * x + d * b * j ∧ 0 ≤ k * y - d * a * j
    refine ⟨d * a * b, mul_pos (mul_pos hd ha) hb, b * y, ?_, ?_⟩
    · have g : d * a * b * x + d * b * (b * y) = d * b * (a * x + b * y) := by ring
      rw [g]
      exact mul_nonneg (mul_pos hd hb).le hs
    · have g : d * a * b * y - d * a * (b * y) = 0 := by ring
      rw [g]
  · linear_combination x * h
  · linear_combination y * h
  · linear_combination u * h
  · linear_combination v * h
  · ring
  · linear_combination d * h

end OMA.MO128668

theorem OMA.solution : type_of% @OMA.S_mo_128668.main := by
  exact OMA.MO128668.main'
