import OMAStatements.S_mo_383501
import Mathlib

namespace OMA.MO383501

open OMA.S_mo_383501

open OMA.S_mo_383501

variable {A B M : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] [AddCommGroup M] [Module ℚ M]
theorem main' : 
    ∀ {C : Type} [CommRing C] [Algebra ℚ C]
    (p : A →ₗ[ℚ] M) (j : B →ₗ[ℚ] A) (r : A →ₐ[ℚ] B) (d : B →ₗ[ℚ] ℚ)
    (h z : B) (u : C →ₐ[ℚ] A) (act : C → M → M),
    Function.Surjective p →
    (∀ a, p a = 0 ↔ ∃ b, d b = 0 ∧ j b = a) →
    d z = 1 → h * z = 0 →
    (∀ b, r (j b) = h * b) →
    (∀ a b, a * j b = j (r a * b)) →
    (∀ a, r a ∈ Algebra.adjoin ℚ ({h} : Set B)) →
    (∀ c, Normalized r (u c)) →
    (∀ c a, p (u c * a) = act c (p a)) →
    (∀ x, ∃ a, p a = x ∧ Normalized r a) ∧
    ∃! μ : M → M → M, ProductRule p r μ ∧
      (∀ x, μ (p 1) x = x) ∧
      (∀ x y, μ x y = μ y x) ∧
      (∀ x y w, μ (μ x y) w = μ x (μ y w)) ∧
      (∀ x y w, μ x (y + w) = μ x y + μ x w) ∧
      (∀ x (q : ℚ) y, μ x (q • y) = q • μ x y) ∧
      (∀ c y, μ (p (u c)) y = act c y)
    := by
  intro C _ _ p j r d h z u act hsurj hker hdz hhz hrj hmod hadj hnorm hact
  have hN : ∀ a : A, OMA.S_mo_383501.Normalized r a ↔ ∃ c : ℚ, r a = algebraMap ℚ B c := fun a => Iff.rfl
  have hform : ∀ a : A, ∃ (c : ℚ) (g : B), r a = algebraMap ℚ B c + h * g := by
    intro a
    refine Algebra.adjoin_induction (p := fun y _ => ∃ (c : ℚ) (g : B), y = algebraMap ℚ B c + h * g) ?_ ?_ ?_ ?_ (hadj a)
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      refine ⟨0, 1, ?_⟩
      rw [hy, map_zero, zero_add, mul_one]
    · intro q
      refine ⟨q, 0, ?_⟩
      rw [mul_zero, add_zero]
    · rintro y1 y2 - - ⟨c1, g1, e1⟩ ⟨c2, g2, e2⟩
      refine ⟨c1 + c2, g1 + g2, ?_⟩
      rw [e1, e2, map_add]
      ring
    · rintro y1 y2 - - ⟨c1, g1, e1⟩ ⟨c2, g2, e2⟩
      refine ⟨c1 * c2, algebraMap ℚ B c1 * g2 + algebraMap ℚ B c2 * g1 + h * g1 * g2, ?_⟩
      rw [e1, e2, map_mul]
      ring
  have hlift : ∀ x : M, ∃ a : A, p a = x ∧ OMA.S_mo_383501.Normalized r a := by
    intro x
    obtain ⟨a, ha⟩ := hsurj x
    obtain ⟨c, g, hg⟩ := hform a
    have hk : p (j (g - d g • z)) = 0 := by
      refine (hker _).mpr ⟨g - d g • z, ?_, rfl⟩
      rw [map_sub, map_smul, hdz, smul_eq_mul, mul_one, sub_self]
    refine ⟨a - j (g - d g • z), ?_, (hN _).mpr ⟨c, ?_⟩⟩
    · rw [map_sub, hk, sub_zero, ha]
    · rw [map_sub r, hrj, hg, mul_sub, mul_smul_comm, hhz, smul_zero, sub_zero]
      ring
  have hk1 : ∀ a b : A, OMA.S_mo_383501.Normalized r a → p b = 0 → p (a * b) = 0 := by
    intro a b hna hb
    obtain ⟨c, hc⟩ := (hN a).mp hna
    obtain ⟨b1, hd1, hj1⟩ := (hker b).mp hb
    refine (hker _).mpr ⟨c • b1, ?_, ?_⟩
    · rw [map_smul, hd1, smul_zero]
    · rw [← hj1, hmod, hc, ← Algebra.smul_def]
  have hk2 : ∀ a b : A, OMA.S_mo_383501.Normalized r a → p a = 0 → p (a * b) = 0 := by
    intro a b hna ha
    obtain ⟨c, hc⟩ := (hN a).mp hna
    obtain ⟨a1, hd1, hj1⟩ := (hker a).mp ha
    obtain ⟨cb, gb, hb⟩ := hform b
    have h1 : h * a1 = algebraMap ℚ B c := by rw [← hrj, hj1, hc]
    have hc0 : c = 0 := by
      have h2 : algebraMap ℚ B c * z = 0 := by rw [← h1, mul_comm h a1, mul_assoc, hhz, mul_zero]
      have h3 : d (c • z) = 0 := by rw [Algebra.smul_def, h2, map_zero]
      rw [map_smul, hdz, smul_eq_mul, mul_one] at h3
      exact h3
    have h4 : h * a1 = 0 := by rw [h1, hc0, map_zero]
    have e : r b * a1 = cb • a1 := by rw [hb, add_mul, mul_right_comm, h4, zero_mul, add_zero, Algebra.smul_def]
    refine (hker _).mpr ⟨cb • a1, ?_, ?_⟩
    · rw [map_smul, hd1, smul_zero]
    · rw [mul_comm a b, ← hj1, hmod, e]
  have hmulN : ∀ a b : A, OMA.S_mo_383501.Normalized r a → OMA.S_mo_383501.Normalized r b → OMA.S_mo_383501.Normalized r (a * b) := by
    intro a b hna hnb
    obtain ⟨c1, hc1⟩ := (hN a).mp hna
    obtain ⟨c2, hc2⟩ := (hN b).mp hnb
    refine (hN _).mpr ⟨c1 * c2, ?_⟩
    rw [map_mul r, hc1, hc2, map_mul]
  have h1N : OMA.S_mo_383501.Normalized r (1 : A) := (hN 1).mpr ⟨1, (map_one r).trans (map_one (algebraMap ℚ B)).symm⟩
  choose s hs1 hs2 using hlift
  have hl : ∀ x : M, ∃ a : A, p a = x ∧ OMA.S_mo_383501.Normalized r a := fun x => ⟨s x, hs1 x, hs2 x⟩
  have hprod : ∀ a b : A, OMA.S_mo_383501.Normalized r a → p (s (p a) * s (p b)) = p (a * b) := by
    intro a b hna
    have e1 : p ((s (p a) - a) * s (p b)) = 0 := by
      refine hk2 _ _ ?_ ?_
      · obtain ⟨c1, hc1⟩ := (hN _).mp (hs2 (p a))
        obtain ⟨c2, hc2⟩ := (hN _).mp hna
        refine (hN _).mpr ⟨c1 - c2, ?_⟩
        rw [map_sub r, hc1, hc2, map_sub]
      · rw [map_sub, hs1, sub_self]
    have e2 : p (a * (s (p b) - b)) = 0 := by
      refine hk1 _ _ hna ?_
      rw [map_sub, hs1, sub_self]
    have e3 : s (p a) * s (p b) = (s (p a) - a) * s (p b) + a * (s (p b) - b) + a * b := by ring
    rw [e3, map_add, map_add, e1, e2, zero_add, zero_add]
  obtain ⟨μ, hμ⟩ : ∃ μ : M → M → M, ∀ a b : A, OMA.S_mo_383501.Normalized r a → μ (p a) (p b) = p (a * b) := ⟨fun x y => p (s x * s y), hprod⟩
  refine ⟨hl, ExistsUnique.intro μ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_⟩
  · intro a hna b
    exact hμ a b hna
  · intro x
    obtain ⟨b, rfl⟩ := hsurj x
    rw [hμ 1 b h1N, one_mul]
  · intro x y
    obtain ⟨a, rfl, hna⟩ := hl x
    obtain ⟨b, rfl, hnb⟩ := hl y
    rw [hμ a b hna, hμ b a hnb, mul_comm]
  · intro x y w
    obtain ⟨a, rfl, hna⟩ := hl x
    obtain ⟨b, rfl, hnb⟩ := hl y
    obtain ⟨c, rfl⟩ := hsurj w
    rw [hμ a b hna, hμ (a * b) c (hmulN a b hna hnb), hμ b c hnb, hμ a (b * c) hna, mul_assoc]
  · intro x y w
    obtain ⟨a, rfl, hna⟩ := hl x
    obtain ⟨b, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := hsurj w
    rw [← map_add p b c, hμ a (b + c) hna, hμ a b hna, hμ a c hna, mul_add, map_add]
  · intro x q y
    obtain ⟨a, rfl, hna⟩ := hl x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← map_smul p q b, hμ a (q • b) hna, hμ a b hna, mul_smul_comm, map_smul]
  · intro c y
    obtain ⟨b, rfl⟩ := hsurj y
    rw [hμ (u c) b (hnorm c), hact]
  · intro μ2 hμ2
    funext x y
    obtain ⟨a, rfl, hna⟩ := hl x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [hμ a b hna]
    exact hμ2.1 a hna b

end OMA.MO383501

theorem OMA.solution : type_of% @OMA.S_mo_383501.main := by
  exact OMA.MO383501.main'
