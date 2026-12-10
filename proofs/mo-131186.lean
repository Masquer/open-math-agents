import OMAStatements.S_mo_131186
import Mathlib

namespace OMA.MO131186

open OMA.S_mo_131186

open OMA.S_mo_131186

abbrev toACG {A : Type} (G : AbGroupData A) (h : IsAbGroup G) : AddCommGroup A :=
  letI : Add A := ⟨G.add⟩
  letI : Zero A := ⟨G.zero⟩
  letI : Neg A := ⟨G.neg⟩
  { add := G.add, zero := G.zero, neg := G.neg,
    add_assoc := h.1, zero_add := h.2.1, add_zero := h.2.2.1, add_comm := h.2.2.2.1,
    neg_add_cancel := fun x => (h.2.2.2.1 (G.neg x) x).trans (h.2.2.2.2 x),
    nsmul := nsmulRec, zsmul := zsmulRec }

theorem main' : 
    (∀ {H G : Type} (GH : AbGroupData H) (GG : AbGroupData G)
      (d : H → G) (frH : H → H) (frG : G → G),
      IsAbGroup GH → IsAbGroup GG →
      IsGroupHom GH GG d → IsGroupHom GH GH frH → IsGroupHom GG GG frG →
      (∀ u : H, d (frH u) = frG (d u)) →
      (IsGroupHom GH GH (langMap GH frH) ∧
        IsGroupHom GG GG (langMap GG frG) ∧
        (∀ u : H, d (langMap GH frH u) = langMap GG frG (d u))) ∧
      ((∀ obj : G × H, HofibMor GH GG d frH obj obj GH.zero) ∧
        (∀ a b c : G × H, ∀ u v : H,
          HofibMor GH GG d frH a b u → HofibMor GH GG d frH b c v →
          HofibMor GH GG d frH a c (GH.add v u)) ∧
        (∀ a b : G × H, ∀ u : H,
          HofibMor GH GG d frH a b u → HofibMor GH GG d frH b a (GH.neg u))) ∧
      (∀ u : H, HofibMor GH GG d frH (GG.zero, GH.zero) (GG.zero, GH.zero) u ↔
        d u = GG.zero ∧ frH u = u) ∧
      ((∀ u : H, d u = GG.zero) → (∀ β : H, ∃ u : H, langMap GH frH u = β) →
        (∀ obj : G × H, HofibObj GG d frG obj ↔ frG obj.1 = obj.1) ∧
        (∀ a b : G × H, (∃ u : H, HofibMor GH GG d frH a b u) ↔ a.1 = b.1) ∧
        (∀ obj : G × H, ∀ u : H, HofibMor GH GG d frH obj obj u ↔ frH u = u))) ∧
    ((∀ x : Fin 3 × Fin 3, f9Fr x = f9Mul x (f9Mul x x)) ∧
      (∀ x : Fin 3 × Fin 3, x ≠ (0, 0) → f9Mul (f9Lang x) x = f9Fr x) ∧
      (∀ x : Fin 3 × Fin 3, x ≠ (0, 0) →
        (f9Lang x = (1, 0) ↔ x = (1, 0) ∨ x = (2, 0))) ∧
      (f9Lang (2, 0) = (1, 0) ∧ ((2 : Fin 3), (0 : Fin 3)) ≠ (1, 0)) ∧
      (∀ y : Fin 3 × Fin 3, y ≠ (0, 0) →
        ((∃ x : Fin 3 × Fin 3, x ≠ (0, 0) ∧ f9Lang x = y) ↔ f9Mul y (f9Fr y) = (1, 0))) ∧
      (∀ x : Fin 2, x ≠ 0 → x = 1)) ∧
    ((∀ a b : Fin 3, dualCube (a, b) = (a, 0)) ∧
      (∀ b : Fin 3, dualMul (1, b) (dualInv1 b) = (1, 0)) ∧
      (∀ b : Fin 3, dualMul (dualCube (1, b)) (dualInv1 b) = (1, -b)) ∧
      (∀ v : Fin 3, ∃ b : Fin 3, -b = v ∧ ∀ b' : Fin 3, -b' = v → b' = b))
    := by
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩⟩
  intro H G GH GG d frH frG hH hG hd hfH hfG hcomm
  let instH : AddCommGroup H := toACG GH hH
  let instG : AddCommGroup G := toACG GG hG
  have d0 : d 0 = 0 := hd.1
  have dadd : ∀ x y : H, d (x + y) = d x + d y := hd.2.1
  have dneg : ∀ x : H, d (-x) = -d x := hd.2.2
  have f0 : frH 0 = 0 := hfH.1
  have fadd : ∀ x y : H, frH (x + y) = frH x + frH y := hfH.2.1
  have fneg : ∀ x : H, frH (-x) = -frH x := hfH.2.2
  have g0 : frG 0 = 0 := hfG.1
  have gadd : ∀ x y : G, frG (x + y) = frG x + frG y := hfG.2.1
  have gneg : ∀ x : G, frG (-x) = -frG x := hfG.2.2
  have lH : ∀ x : H, langMap GH frH x = frH x - x := fun x => (sub_eq_add_neg (frH x) x).symm
  have lG : ∀ x : G, langMap GG frG x = frG x - x := fun x => (sub_eq_add_neg (frG x) x).symm
  have dsub : ∀ x y : H, d (x - y) = d x - d y := by
    intro x y
    rw [sub_eq_add_neg x y, dadd, dneg, ← sub_eq_add_neg]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show langMap GH frH (0 : H) = 0
    rw [lH, f0, sub_zero]
  · intro x y
    show langMap GH frH (x + y) = langMap GH frH x + langMap GH frH y
    rw [lH, lH, lH, fadd]
    abel
  · intro x
    show langMap GH frH (-x) = -langMap GH frH x
    rw [lH, lH, fneg]
    abel
  · show langMap GG frG (0 : G) = 0
    rw [lG, g0, sub_zero]
  · intro x y
    show langMap GG frG (x + y) = langMap GG frG x + langMap GG frG y
    rw [lG, lG, lG, gadd]
    abel
  · intro x
    show langMap GG frG (-x) = -langMap GG frG x
    rw [lG, lG, gneg]
    abel
  · intro u
    rw [lH, lG, dsub, hcomm]
  · intro obj
    refine ⟨?_, ?_⟩
    · show d 0 + obj.1 = obj.1
      rw [d0, zero_add]
    · show langMap GH frH 0 + obj.2 = obj.2
      rw [lH, f0, sub_zero, zero_add]
  · intro a b c u v h1 h2
    have h1a : d u + a.1 = b.1 := h1.1
    have h1b : langMap GH frH u + a.2 = b.2 := h1.2
    have h2a : d v + b.1 = c.1 := h2.1
    have h2b : langMap GH frH v + b.2 = c.2 := h2.2
    refine ⟨?_, ?_⟩
    · show d (v + u) + a.1 = c.1
      rw [← h2a, ← h1a, dadd]
      abel
    · show langMap GH frH (v + u) + a.2 = c.2
      rw [← h2b, ← h1b, lH, lH, lH, fadd]
      abel
  · intro a b u h
    have ha : d u + a.1 = b.1 := h.1
    have hb : langMap GH frH u + a.2 = b.2 := h.2
    refine ⟨?_, ?_⟩
    · show d (-u) + b.1 = a.1
      rw [← ha, dneg]
      abel
    · show langMap GH frH (-u) + b.2 = a.2
      rw [← hb, lH, lH, fneg]
      abel
  · intro u
    show (d u + 0 = 0 ∧ langMap GH frH u + 0 = 0) ↔ (d u = 0 ∧ frH u = u)
    rw [add_zero, add_zero, lH, sub_eq_zero]
  · intro hd0 hsurj
    have hd0' : ∀ u : H, d u = 0 := hd0
    refine ⟨?_, ?_, ?_⟩
    · intro obj
      show d obj.2 + langMap GG frG obj.1 = 0 ↔ frG obj.1 = obj.1
      rw [hd0', zero_add, lG, sub_eq_zero]
    · intro a b
      constructor
      · intro hu
        obtain ⟨u, hu1⟩ := hu
        have h1 : d u + a.1 = b.1 := hu1.1
        rw [hd0', zero_add] at h1
        exact h1
      · intro hab
        obtain ⟨u, hu⟩ := hsurj (b.2 - a.2)
        refine ⟨u, ?_, ?_⟩
        · show d u + a.1 = b.1
          rw [hd0', zero_add]
          exact hab
        · show langMap GH frH u + a.2 = b.2
          rw [hu, sub_add_cancel]
    · intro obj u
      constructor
      · intro h
        have h2 : langMap GH frH u + obj.2 = obj.2 := h.2
        rw [lH] at h2
        have h3 : frH u - u + obj.2 = 0 + obj.2 := by
          rw [zero_add]
          exact h2
        exact sub_eq_zero.mp (add_right_cancel h3)
      · intro h
        refine ⟨?_, ?_⟩
        · show d u + obj.1 = obj.1
          rw [hd0', zero_add]
        · show langMap GH frH u + obj.2 = obj.2
          rw [lH, h, sub_self, zero_add]

end OMA.MO131186

theorem OMA.solution : type_of% @OMA.S_mo_131186.main := by
  exact OMA.MO131186.main'
