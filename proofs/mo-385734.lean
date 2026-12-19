import OMAStatements.S_mo_385734
import Mathlib

namespace OMA.MO385734

open OMA.S_mo_385734

open OMA.S_mo_385734

open OMA.S_mo_385734
theorem main' : 
    ∀ {Curve : Type} (overQ : Curve → Prop) (genus : Curve → Int)
      (maps : Curve → Curve → Prop) (leg : R → Curve)
      (isog : Curve → Curve → Prop)
      (weak : (Mat → Prop) → Curve → Prop)
      (compact : (Mat → Prop) → Curve) (X₁ : Int → Curve),
    (∀ t, valid t → valid (bar t) →
      (∃ x, x ∈ branch t ∧ x ∉ branch (bar t)) →
      (∃ y, y ∈ branch (bar t) ∧ y ∉ branch t) →
      ∀ b : List (Option R), b.Nodup →
        (∀ x, x ∈ b ↔ x ∈ branch t ∨ x ∈ branch (bar t)) →
      ∃ X, overQ X ∧ maps X (leg t) ∧
        2 * genus X - 2 = 4 * (-2) + (b.length : Int) * 2) →
    (∀ X Y Z, maps X Y → maps Y Z → maps X Z) →
    (∀ G X, congruence G → 2 ≤ genus X → weak G X → maps (compact G) X) →
    (∀ G n m, congruence G → 0 < n → 0 < m →
      (∀ A, gammaOne m A → ∃ Q, G Q ∧ diagLeft n A = diagRight n Q) →
      maps (X₁ m) (compact G)) →
    (∀ m t, 0 < m → valid t → maps (X₁ m) (leg t) → isog (leg t) (leg (bar t))) →
    (∀ t u, valid t → valid u → isog (leg t) (leg u) → (integralAt t ↔ integralAt u)) →
    ∃ X, overQ X ∧ genus X = 2 ∧ ∀ G, congruence G → ¬ weak G X
    := by
  intro Curve overQ genus maps leg isog weak compact X₁ h1 h2 h3 h4 h5 h6
  have mulc : ∀ x y : R, mul x y = mul y x := by
    intro x y
    exact Prod.ext (by show x.1*y.1+2*x.2*y.2 = y.1*x.1+2*y.2*x.2; ring) (by show x.1*y.2+x.2*y.1 = y.1*x.2+y.2*x.1; ring)
  have vt : valid ((1, 2) : R) := ⟨by decide, by decide⟩
  have vbt : valid (bar ((1, 2) : R)) := ⟨by decide, by decide⟩
  have hnodup : ([none, some (0, 0), some (1, 0), some (1, 2), some (bar (1, 2))] : List (Option R)).Nodup := by decide
  have hmem : ∀ x : Option R, x ∈ ([none, some (0, 0), some (1, 0), some (1, 2), some (bar (1, 2))] : List (Option R)) ↔ x ∈ branch ((1, 2) : R) ∨ x ∈ branch (bar ((1, 2) : R)) := by
    intro x
    simp only [branch, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  obtain ⟨X, hXQ, hXmap, hXg⟩ := h1 (1, 2) vt vbt ⟨some (1, 2), by decide, by decide⟩ ⟨some (bar (1, 2)), by decide, by decide⟩ _ hnodup hmem
  have hXg' : 2 * genus X - 2 = 4 * (-2) + (5 : Int) * 2 := hXg
  have hg : genus X = 2 := by omega
  refine ⟨X, hXQ, hg, ?_⟩
  intro G hG hw
  obtain ⟨N, hN, hprin⟩ := hG
  have hm1 : maps (compact G) X := h3 G X ⟨N, hN, hprin⟩ (by omega) hw
  have hm2 : maps (X₁ (N * N)) (compact G) := by
    refine h4 G N (N * N) ⟨N, hN, hprin⟩ hN (mul_pos hN hN) ?_
    rintro A ⟨a, b, c, d, rfl⟩
    refine ⟨(1 + N * (N * a), N * b, N * c, 1 + N * (N * d)), hprin _ ⟨N * a, b, c, N * d, rfl⟩, ?_⟩
    show (N * (1 + N * N * a), N * b, N * N * c, 1 + N * N * d) = (N * (1 + N * (N * a)), N * b, N * (N * c), 1 + N * (N * d))
    rw [mul_assoc N N a, mul_assoc N N c, mul_assoc N N d]
  have hm3 : maps (X₁ (N * N)) (leg (1, 2)) := h2 _ _ _ (h2 _ _ _ hm2 hm1) hXmap
  have hiff := h6 (1, 2) (bar (1, 2)) vt vbt (h5 (N * N) (1, 2) (mul_pos hN hN) vt hm3)
  have hint : integralAt ((1, 2) : R) := ⟨num (1, 2), den (1, 2), mulc _ _, by decide⟩
  obtain ⟨a, b, hab, hb⟩ := hiff.mp hint
  have hn : num (bar ((1, 2) : R)) = (241920, -128512) := by decide
  have hd : den (bar ((1, 2) : R)) = (72, -32) := by decide
  rw [hn, hd] at hab
  have e1 := congrArg Prod.fst hab
  have e2 := congrArg Prod.snd hab
  simp only [mul] at e1 e2
  omega

end OMA.MO385734

theorem OMA.solution : type_of% @OMA.S_mo_385734.main := by
  exact OMA.MO385734.main'
