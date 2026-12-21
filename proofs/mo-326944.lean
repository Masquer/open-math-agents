import OMAStatements.S_mo_326944
import Mathlib

namespace OMA.MO326944

open OMA.S_mo_326944

open OMA.S_mo_326944

theorem main' : 
    (∀ p, critical p → ¬central p ∧
      (p.1.c * p.2.2.c) * (p.2.1.c * p.2.2.c) * (-p.2.2.c) ≠ 0) ∧
    (atIndex 0).ncard = 1 ∧ (atIndex 1).ncard = 2 ∧
    (atIndex 2).ncard = 2 ∧ (atIndex 3).ncard = 1 ∧
    (∀ r s t : ℕ, (atIndex 0).ncard = 1 + r → (atIndex 1).ncard = 2 + r + s →
      (atIndex 2).ncard = 2 + s + t → r = 0 ∧ s = 0 ∧ t = 0) ∧
    obstruction
    := by
  have hext : ∀ q r : OMA.S_mo_326944.Circle, q.c = r.c → q.s = r.s → q = r := by
    rintro ⟨c1, s1, _⟩ ⟨c2, s2, _⟩ h1 h2
    obtain rfl : c1 = c2 := h1
    obtain rfl : s1 = s2 := h2
    rfl
  obtain ⟨cp, hcp1, hcp2⟩ : ∃ q : OMA.S_mo_326944.Circle, q.c = 1 ∧ q.s = 0 := ⟨⟨1, 0, by norm_num⟩, rfl, rfl⟩
  obtain ⟨cm, hcm1, hcm2⟩ : ∃ q : OMA.S_mo_326944.Circle, q.c = -1 ∧ q.s = 0 := ⟨⟨-1, 0, by norm_num⟩, rfl, rfl⟩
  have hm : ¬ cm.c = 1 := by
    rw [hcm1]
    norm_num
  have hne : cp ≠ cm := by
    intro h
    have h2 := hcp1
    rw [h, hcm1] at h2
    norm_num at h2
  have hS : ∀ a b c : OMA.S_mo_326944.Circle, OMA.S_mo_326944.critical (a, b, c) → ¬(a.c = 1 ∧ b.c = 1) ∧ a.s = 0 ∧ b.s = 0 ∧ c.s = 0 := by
    intro a b c hc
    rcases hc with ⟨-, h1, h2⟩ | ⟨h0, h1, h2, h3⟩
    · exfalso
      have hu := c.unit
      have h1b : c.c = 0 := h1
      have h2b : c.s = 0 := h2
      rw [h1b, h2b] at hu
      norm_num at hu
    · have h3b : c.s = 0 := h3
      have hu := c.unit
      rw [h3b] at hu
      have hc0 : c.c ≠ 0 := by
        intro h
        rw [h] at hu
        norm_num at hu
      have h1b : a.s * c.c = 0 := h1
      have h2b : b.s * c.c = 0 := h2
      exact ⟨h0, (mul_eq_zero.mp h1b).resolve_right hc0, (mul_eq_zero.mp h2b).resolve_right hc0, h3b⟩
  have hpm : ∀ q : OMA.S_mo_326944.Circle, q.s = 0 → q = cp ∨ q = cm := by
    intro q hq
    have hu := q.unit
    rw [hq] at hu
    have h1 : (q.c - 1) * (q.c + 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left
      exact hext q cp (by rw [hcp1]; linear_combination h2) (by rw [hq, hcp2])
    · right
      exact hext q cm (by rw [hcm1]; linear_combination h2) (by rw [hq, hcm2])
  have hA : ∀ p : OMA.S_mo_326944.Point, OMA.S_mo_326944.critical p → p = (cp, cm, cp) ∨ p = (cm, cp, cp) ∨ p = (cm, cm, cp) ∨ p = (cp, cm, cm) ∨ p = (cm, cp, cm) ∨ p = (cm, cm, cm) := by
    rintro ⟨a, b, c⟩ hc
    obtain ⟨hn, h1, h2, h3⟩ := hS a b c hc
    rcases hpm a h1 with ea | ea
    · rcases hpm b h2 with eb | eb
      · exact (hn ⟨by rw [ea]; exact hcp1, by rw [eb]; exact hcp1⟩).elim
      · rcases hpm c h3 with ec | ec
        · rw [ea, eb, ec]
          exact Or.inl rfl
        · rw [ea, eb, ec]
          exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases hpm b h2 with eb | eb
      · rcases hpm c h3 with ec | ec
        · rw [ea, eb, ec]
          exact Or.inr (Or.inl rfl)
        · rw [ea, eb, ec]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases hpm c h3 with ec | ec
        · rw [ea, eb, ec]
          exact Or.inr (Or.inr (Or.inl rfl))
        · rw [ea, eb, ec]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hcr : ∀ a b c : OMA.S_mo_326944.Circle, a.s = 0 → b.s = 0 → c.s = 0 → ¬(a.c = 1 ∧ b.c = 1) → OMA.S_mo_326944.critical (a, b, c) := by
    intro a b c h1 h2 h3 h4
    refine Or.inr ⟨h4, ?_, ?_, h3⟩
    · show a.s * c.c = 0
      rw [h1, zero_mul]
    · show b.s * c.c = 0
      rw [h2, zero_mul]
  have hidx : ∀ (a b c : OMA.S_mo_326944.Circle) (x y z : ℝ), a.c = x → b.c = y → c.c = z → OMA.S_mo_326944.index (a, b, c) = OMA.S_mo_326944.negCount (x * z) + OMA.S_mo_326944.negCount (y * z) + OMA.S_mo_326944.negCount (-z) := by
    intro a b c x y z h1 h2 h3
    show OMA.S_mo_326944.negCount (a.c * c.c) + OMA.S_mo_326944.negCount (b.c * c.c) + OMA.S_mo_326944.negCount (-c.c) = _
    rw [h1, h2, h3]
  have c1 : OMA.S_mo_326944.critical (cp, cm, cp) := hcr cp cm cp hcp2 hcm2 hcp2 (fun h => hm h.2)
  have c2 : OMA.S_mo_326944.critical (cm, cp, cp) := hcr cm cp cp hcm2 hcp2 hcp2 (fun h => hm h.1)
  have c3 : OMA.S_mo_326944.critical (cm, cm, cp) := hcr cm cm cp hcm2 hcm2 hcp2 (fun h => hm h.1)
  have c4 : OMA.S_mo_326944.critical (cp, cm, cm) := hcr cp cm cm hcp2 hcm2 hcm2 (fun h => hm h.2)
  have c5 : OMA.S_mo_326944.critical (cm, cp, cm) := hcr cm cp cm hcm2 hcp2 hcm2 (fun h => hm h.1)
  have c6 : OMA.S_mo_326944.critical (cm, cm, cm) := hcr cm cm cm hcm2 hcm2 hcm2 (fun h => hm h.1)
  have i1 : OMA.S_mo_326944.index (cp, cm, cp) = 2 := by
    rw [hidx cp cm cp 1 (-1) 1 hcp1 hcm1 hcp1]
    norm_num [OMA.S_mo_326944.negCount]
  have i2 : OMA.S_mo_326944.index (cm, cp, cp) = 2 := by
    rw [hidx cm cp cp (-1) 1 1 hcm1 hcp1 hcp1]
    norm_num [OMA.S_mo_326944.negCount]
  have i3 : OMA.S_mo_326944.index (cm, cm, cp) = 3 := by
    rw [hidx cm cm cp (-1) (-1) 1 hcm1 hcm1 hcp1]
    norm_num [OMA.S_mo_326944.negCount]
  have i4 : OMA.S_mo_326944.index (cp, cm, cm) = 1 := by
    rw [hidx cp cm cm 1 (-1) (-1) hcp1 hcm1 hcm1]
    norm_num [OMA.S_mo_326944.negCount]
  have i5 : OMA.S_mo_326944.index (cm, cp, cm) = 1 := by
    rw [hidx cm cp cm (-1) 1 (-1) hcm1 hcp1 hcm1]
    norm_num [OMA.S_mo_326944.negCount]
  have i6 : OMA.S_mo_326944.index (cm, cm, cm) = 0 := by
    rw [hidx cm cm cm (-1) (-1) (-1) hcm1 hcm1 hcm1]
    norm_num [OMA.S_mo_326944.negCount]
  have e0 : OMA.S_mo_326944.atIndex 0 = {(cm, cm, cm)} := by
    ext p
    constructor
    · rintro ⟨hc, hi⟩
      rcases hA p hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (i1.symm.trans hi) (by decide) | exact absurd (i2.symm.trans hi) (by decide) | exact absurd (i3.symm.trans hi) (by decide) | exact absurd (i4.symm.trans hi) (by decide) | exact absurd (i5.symm.trans hi) (by decide) | exact absurd (i6.symm.trans hi) (by decide) | exact Set.mem_singleton _
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      rw [hp]
      exact ⟨c6, i6⟩
  have e3 : OMA.S_mo_326944.atIndex 3 = {(cm, cm, cp)} := by
    ext p
    constructor
    · rintro ⟨hc, hi⟩
      rcases hA p hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (i1.symm.trans hi) (by decide) | exact absurd (i2.symm.trans hi) (by decide) | exact absurd (i3.symm.trans hi) (by decide) | exact absurd (i4.symm.trans hi) (by decide) | exact absurd (i5.symm.trans hi) (by decide) | exact absurd (i6.symm.trans hi) (by decide) | exact Set.mem_singleton _
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      rw [hp]
      exact ⟨c3, i3⟩
  have e1 : OMA.S_mo_326944.atIndex 1 = {(cp, cm, cm), (cm, cp, cm)} := by
    ext p
    constructor
    · rintro ⟨hc, hi⟩
      rcases hA p hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (i1.symm.trans hi) (by decide) | exact absurd (i2.symm.trans hi) (by decide) | exact absurd (i3.symm.trans hi) (by decide) | exact absurd (i4.symm.trans hi) (by decide) | exact absurd (i5.symm.trans hi) (by decide) | exact absurd (i6.symm.trans hi) (by decide) | exact Set.mem_singleton _ | exact Set.mem_insert _ _ | exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hp
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp
      · rw [hp]
        exact ⟨c4, i4⟩
      · rw [hp]
        exact ⟨c5, i5⟩
  have e2 : OMA.S_mo_326944.atIndex 2 = {(cp, cm, cp), (cm, cp, cp)} := by
    ext p
    constructor
    · rintro ⟨hc, hi⟩
      rcases hA p hc with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (i1.symm.trans hi) (by decide) | exact absurd (i2.symm.trans hi) (by decide) | exact absurd (i3.symm.trans hi) (by decide) | exact absurd (i4.symm.trans hi) (by decide) | exact absurd (i5.symm.trans hi) (by decide) | exact absurd (i6.symm.trans hi) (by decide) | exact Set.mem_singleton _ | exact Set.mem_insert _ _ | exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hp
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp
      · rw [hp]
        exact ⟨c1, i1⟩
      · rw [hp]
        exact ⟨c2, i2⟩
  have n0 : (OMA.S_mo_326944.atIndex 0).ncard = 1 := by
    rw [e0]
    exact Set.ncard_singleton _
  have n3 : (OMA.S_mo_326944.atIndex 3).ncard = 1 := by
    rw [e3]
    exact Set.ncard_singleton _
  have n1 : (OMA.S_mo_326944.atIndex 1).ncard = 2 := by
    rw [e1]
    exact Set.ncard_pair (fun h => hne (congrArg Prod.fst h))
  have n2 : (OMA.S_mo_326944.atIndex 2).ncard = 2 := by
    rw [e2]
    exact Set.ncard_pair (fun h => hne (congrArg Prod.fst h))
  refine ⟨?_, n0, n1, n2, n3, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ hc
    obtain ⟨hn, h1, h2, h3⟩ := hS a b c hc
    refine ⟨hn, ?_⟩
    have sq : ∀ q : OMA.S_mo_326944.Circle, q.s = 0 → q.c ≠ 0 := by
      intro q hq h
      have hu := q.unit
      rw [hq, h] at hu
      norm_num at hu
    show (a.c * c.c) * (b.c * c.c) * (-c.c) ≠ 0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sq a h1) (sq c h3)) (mul_ne_zero (sq b h2) (sq c h3))) (neg_ne_zero.mpr (sq c h3))
  · intro r s t h0 h1 h2
    rw [n0] at h0
    rw [n1] at h1
    rw [n2] at h2
    omega
  · intro A B _ f g m₂ m₃ U W hg0 hsurj hinj hm2 hm3
    obtain ⟨a, ha⟩ := hsurj (1, 0, 0) (by simp [OMA.S_mo_326944.d])
    obtain ⟨b, hb⟩ := hsurj (0, 1, 0) (by simp [OMA.S_mo_326944.d])
    have hz : ∀ x y : A, (f x).2.2 = 0 → (f y).2.2 = 0 → m₂ x y = 0 := by
      intro x y h1 h2
      apply hinj (m₂ x y) (0, 0, (f x).1 * (f y).2.1 - (f x).2.1 * (f y).1 - (U x y).2.2)
      have e : g (m₂ x y) = OMA.S_mo_326944.wedge (f x) (f y) - OMA.S_mo_326944.d (U x y) := eq_sub_of_add_eq (hm2 x y)
      rw [e]
      ext <;> simp [OMA.S_mo_326944.wedge, OMA.S_mo_326944.d, h1, h2]
    have ma : m₂ a a = 0 := hz a a (by rw [ha]) (by rw [ha])
    have mab : m₂ a b = 0 := hz a b (by rw [ha]) (by rw [hb])
    have u1 : (U a b).2.2 = 1 := by
      have h := hm2 a b
      rw [mab, hg0, ha, hb] at h
      have hq := congrArg Prod.fst h
      simpa [OMA.S_mo_326944.wedge, OMA.S_mo_326944.d] using hq
    refine ⟨a, b, fun hm3z => ?_⟩
    have h := hm3 a a b ma mab
    rw [hm3z, hg0, ha, hb] at h
    have hq := congrArg (fun q : OMA.S_mo_326944.Forms => q.2.1) h
    simp [OMA.S_mo_326944.wedge, OMA.S_mo_326944.d, u1] at hq

end OMA.MO326944

theorem OMA.solution : type_of% @OMA.S_mo_326944.main := by
  exact OMA.MO326944.main'
