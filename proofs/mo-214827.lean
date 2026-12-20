import OMAStatements.S_mo_214827
import Mathlib

namespace OMA.MO214827

open OMA.S_mo_214827

open OMA.S_mo_214827

theorem main' : 
    (∀ (R : Type) [CommRing R] (u v t s r : R),
      (incidence u v t 1 s ↔ t = u*s ∧ v = (u*s-2)*s) ∧
      (incidence u v t r 1 ↔ t = v*r+2 ∧ u = (v*r+2)*r)) ∧
    (∀ (R : Type) [CommRing R] (u v t h : R), 2*h = 1 → u*v = t*(t-2) →
      (t*h + (t-2)*(-h) = 1) ∧
      (∀ k, t*k = 1 → incidence u v t (u*k) 1) ∧
      (∀ k, (t-2)*k = 1 → incidence u v t 1 (v*k)) ∧
      (∀ a b c d, incidence u v t a b → incidence u v t c d → a*d = b*c)) ∧
    (∀ (R : Type) [CommRing R] (u v t s r : R), incidence u v t 1 s → s*r = 1 →
      ∀ c, ∃ x ∈ Subring.closure ({u,s} : Set R),
        ∃ y ∈ Subring.closure ({v,r} : Set R), chart u s r c = x-y) ∧
    (∀ (R : Type) [CommRing R] [CharP R 2] (a b : R), incidence 0 0 0 a b) ∧
    (∃ f : L, left f ∧ f ≠ 0) ∧
    (∀ f : L, ∃ x y, left x ∧ right y ∧ x-y = f) ∧
    (∀ x y, left x → right y → x-y = 0 → x = 0 ∧ y = 0)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u v t s r
    unfold OMA.S_mo_214827.incidence
    constructor
    · constructor
      · rintro ⟨-, h2, h3⟩
        exact ⟨by linear_combination h2, by linear_combination h3 + s * h2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ring, by ring, by ring⟩
    · constructor
      · rintro ⟨-, h2, h3⟩
        exact ⟨by linear_combination (-1 : R) * h3, by linear_combination (-1 : R) * h2 - r * h3⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ring, by ring, by ring⟩
  · intro R _ u v t h hh huv
    unfold OMA.S_mo_214827.incidence
    refine ⟨by linear_combination hh, fun k hk => ⟨huv, by linear_combination u * hk, by linear_combination k * huv + (t - 2) * hk⟩, fun k hk => ⟨huv, by linear_combination (-k) * huv - t * hk, by linear_combination (-v) * hk⟩, ?_⟩
    rintro a b c d ⟨-, h1a, h2a⟩ ⟨-, h1c, h2c⟩
    linear_combination h * d * h1a - h * b * h1c - h * c * h2a + h * a * h2c - (a * d - b * c) * hh
  · intro R _ u v t s r hinc hsr
    obtain ⟨-, h2, h3⟩ := hinc
    have hu' : u = (v * r + 1 + 1) * r := by linear_combination (-u - r * (t - 2)) * hsr - r * h2 - r * r * h3
    have hu : u ∈ Subring.closure ({u, s} : Set R) := Subring.subset_closure (by simp)
    have hs : s ∈ Subring.closure ({u, s} : Set R) := Subring.subset_closure (by simp)
    have hv : v ∈ Subring.closure ({v, r} : Set R) := Subring.subset_closure (by simp)
    have hr : r ∈ Subring.closure ({v, r} : Set R) := Subring.subset_closure (by simp)
    generalize Subring.closure ({u, s} : Set R) = A at hu hs ⊢
    generalize Subring.closure ({v, r} : Set R) = B at hv hr ⊢
    have huB : u ∈ B := by
      rw [hu']
      exact mul_mem (add_mem (add_mem (mul_mem hv hr) (one_mem B)) (one_mem B)) hr
    have term : ∀ (z : ℤ) (i j k : ℕ), ∃ x ∈ A, ∃ y ∈ B, (z : R) * u ^ i * s ^ j * r ^ k = x - y := by
      intro z i j k
      rcases Nat.lt_or_ge j k with hjk | hkj
      · obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
        refine ⟨0, zero_mem A, -((z : R) * u ^ i * r ^ d), neg_mem (mul_mem (mul_mem (intCast_mem B z) (pow_mem huB i)) (pow_mem hr d)), ?_⟩
        have e : (z : R) * u ^ i * s ^ j * r ^ (j + d) = (z : R) * u ^ i * r ^ d * (s * r) ^ j := by ring
        rw [e, hsr, one_pow, mul_one, zero_sub, neg_neg]
      · obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
        refine ⟨(z : R) * u ^ i * s ^ d, mul_mem (mul_mem (intCast_mem A z) (pow_mem hu i)) (pow_mem hs d), 0, zero_mem B, ?_⟩
        have e : (z : R) * u ^ i * s ^ (k + d) * r ^ k = (z : R) * u ^ i * s ^ d * (s * r) ^ k := by ring
        rw [e, hsr, one_pow, mul_one, sub_zero]
    have hom : ∀ w1 w2 : R, (∃ x ∈ A, ∃ y ∈ B, w1 = x - y) → (∃ x ∈ A, ∃ y ∈ B, w2 = x - y) → ∃ x ∈ A, ∃ y ∈ B, w1 + w2 = x - y := by
      rintro w1 w2 ⟨x1, hx1, y1, hy1, rfl⟩ ⟨x2, hx2, y2, hy2, rfl⟩
      exact ⟨x1 + x2, add_mem hx1 hx2, y1 + y2, add_mem hy1 hy2, by ring⟩
    intro c
    unfold OMA.S_mo_214827.chart Finsupp.sum
    refine Finset.sum_induction _ (fun w => ∃ x ∈ A, ∃ y ∈ B, w = x - y) hom ⟨0, zero_mem A, 0, zero_mem B, by ring⟩ ?_
    intro n _
    exact term (c n) n.1 n.2.1 n.2.2
  · intro R _ _ a b
    unfold OMA.S_mo_214827.incidence
    have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
    exact ⟨by ring, by ring, by linear_combination b * h2⟩
  · refine ⟨Finsupp.single 0 1, ?_, Finsupp.single_ne_zero.mpr (by decide)⟩
    intro i hi
    have h0 : ¬ (0 : ℤ) = i := by omega
    rw [Finsupp.single_apply, if_neg h0]
  · intro f
    refine ⟨f.filter (fun i => 0 ≤ i), -(f.filter (fun i => ¬ 0 ≤ i)), ?_, ?_, ?_⟩
    · intro i hi
      exact Finsupp.filter_apply_neg (fun i : ℤ => 0 ≤ i) f (not_le.mpr hi)
    · intro i hi
      rw [Finsupp.neg_apply, Finsupp.filter_apply_neg (fun i : ℤ => ¬ 0 ≤ i) f (not_not.mpr hi), neg_zero]
    · rw [sub_neg_eq_add]
      exact Finsupp.filter_add_filter_not f _
  · intro x y hx hy hxy
    have e : x = y := sub_eq_zero.mp hxy
    subst e
    have h0 : x = 0 := by
      ext i
      rcases lt_or_ge i 0 with hi | hi
      · exact hx i hi
      · exact hy i hi
    exact ⟨h0, h0⟩

end OMA.MO214827

theorem OMA.solution : type_of% @OMA.S_mo_214827.main := by
  exact OMA.MO214827.main'
