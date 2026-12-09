import OMAStatements.S_mo_167844
import Mathlib

namespace OMA.MO167844

noncomputable def e1 : ℚ × ZMod 2 := (1, 0)
noncomputable def e2 : ℚ × ZMod 2 := (0, 1)
noncomputable def hf : ℚ × ZMod 2 := (1 / 2, 0)
noncomputable def zz (d : ℕ) : ℚ × ZMod 2 := ((d : ℚ)⁻¹, 0)

theorem E1 : e1 + e2 = 1 := by
  refine Prod.ext ?_ ?_ <;> simp [e1, e2]

theorem E2 : hf * (1 + 1) = e1 := by
  refine Prod.ext ?_ ?_
  · simp [hf, e1]
    norm_num
  · simp [hf, e1]

theorem two_zmod : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmod2_cases : ∀ ε : ZMod 2, ε = 0 ∨ ε = 1 := by decide

theorem E3 : e2 * (1 + 1) = 0 := by
  refine Prod.ext ?_ ?_
  · simp [e2]
  · simp [e2, two_zmod]

theorem Ez (d : ℕ) (hd : d ≠ 0) : zz d * ((d : ℕ) : ℚ × ZMod 2) = e1 := by
  refine Prod.ext ?_ ?_
  · simp [zz, e1, hd]
  · simp [zz, e1]

theorem Ez2 (d : ℕ) : zz d * e1 = zz d := by
  refine Prod.ext ?_ ?_ <;> simp [zz, e1]

theorem Eq (q : ℚ) : ((q, (0 : ZMod 2)) : ℚ × ZMod 2) = ((q.num : ℤ) : ℚ × ZMod 2) * zz q.den := by
  refine Prod.ext ?_ ?_
  · simp only [zz, Prod.fst_mul, Prod.fst_intCast]
    rw [← div_eq_mul_inv, Rat.num_div_den]
  · simp [zz]

theorem part1 (S : Type) [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) : f = g := by
  have hA : f hf * (1 + 1) = f e1 := by rw [← E2, map_mul, map_add, map_one]
  have hA' : g hf * (1 + 1) = g e1 := by rw [← E2, map_mul, map_add, map_one]
  have hB : f e2 * (1 + 1) = 0 := by
    have h := congrArg f E3
    rwa [map_mul, map_add, map_one, map_zero] at h
  have hB' : g e2 * (1 + 1) = 0 := by
    have h := congrArg g E3
    rwa [map_mul, map_add, map_one, map_zero] at h
  have hAB : f e1 + f e2 = 1 := by rw [← map_add, E1, map_one]
  have hAB' : g e1 + g e2 = 1 := by rw [← map_add, E1, map_one]
  have c1 : f e1 * g e2 = 0 := by
    calc f e1 * g e2 = f hf * (1 + 1) * g e2 := by rw [hA]
      _ = f hf * (g e2 * (1 + 1)) := by ring
      _ = 0 := by rw [hB', mul_zero]
  have c2 : g e1 * f e2 = 0 := by
    calc g e1 * f e2 = g hf * (1 + 1) * f e2 := by rw [hA']
      _ = g hf * (f e2 * (1 + 1)) := by ring
      _ = 0 := by rw [hB, mul_zero]
  have hA_eq : f e1 = g e1 := by
    calc f e1 = f e1 * (g e1 + g e2) := by rw [hAB', mul_one]
      _ = f e1 * g e1 + f e1 * g e2 := mul_add _ _ _
      _ = f e1 * g e1 := by rw [c1, add_zero]
      _ = g e1 * f e1 + g e1 * f e2 := by rw [c2, add_zero, mul_comm]
      _ = g e1 * (f e1 + f e2) := (mul_add _ _ _).symm
      _ = g e1 := by rw [hAB, mul_one]
  have hB_eq : f e2 = g e2 := by
    calc f e2 = (g e1 + g e2) * f e2 := by rw [hAB', one_mul]
      _ = g e1 * f e2 + g e2 * f e2 := add_mul _ _ _
      _ = g e2 * f e2 := by rw [c2, zero_add]
      _ = f e1 * g e2 + f e2 * g e2 := by rw [c1, zero_add, mul_comm]
      _ = (f e1 + f e2) * g e2 := (add_mul _ _ _).symm
      _ = g e2 := by rw [hAB, one_mul]
  have hneg : f (-1) = g (-1) := by
    have h1 : f (-1) + 1 = 0 := by
      have h := congrArg f (neg_add_cancel (1 : ℚ × ZMod 2))
      rwa [map_add, map_one, map_zero] at h
    have h2 : 1 + g (-1) = 0 := by
      have h := congrArg g (add_neg_cancel (1 : ℚ × ZMod 2))
      rwa [map_add, map_one, map_zero] at h
    calc f (-1) = f (-1) + (1 + g (-1)) := by rw [h2, add_zero]
      _ = (f (-1) + 1) + g (-1) := (add_assoc _ _ _).symm
      _ = g (-1) := by rw [h1, zero_add]
  have hz : ∀ d : ℕ, d ≠ 0 → f (zz d) = g (zz d) := by
    intro d hd
    have hfz : f (zz d) * (d : S) = f e1 := by rw [← Ez d hd, map_mul, map_natCast]
    have hgz : g (zz d) * (d : S) = g e1 := by rw [← Ez d hd, map_mul, map_natCast]
    calc f (zz d) = f (zz d) * f e1 := by rw [← map_mul, Ez2]
      _ = f (zz d) * (g (zz d) * (d : S)) := by rw [hA_eq, hgz]
      _ = g (zz d) * (f (zz d) * (d : S)) := by ring
      _ = g (zz d) * g e1 := by rw [hfz, hA_eq]
      _ = g (zz d) := by rw [← map_mul, Ez2]
  have hint : ∀ m : ℤ, f ((m : ℤ) : ℚ × ZMod 2) = g ((m : ℤ) : ℚ × ZMod 2) := by
    intro m
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [Int.cast_natCast, map_natCast, map_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul, map_mul, map_mul, hneg,
        map_natCast, map_natCast]
  apply RingHom.ext
  rintro ⟨q, ε⟩
  have Edec : ((q, ε) : ℚ × ZMod 2) = (q, 0) + (0, ε) := by
    refine Prod.ext ?_ ?_ <;> simp
  have ha : f (q, 0) = g (q, 0) := by
    rw [Eq q, map_mul, map_mul, hint, hz q.den q.den_nz]
  have hb : f (0, ε) = g (0, ε) := by
    have hε : ε = 0 ∨ ε = 1 := zmod2_cases ε
    rcases hε with rfl | rfl
    · have h0 : (((0 : ℚ), (0 : ZMod 2)) : ℚ × ZMod 2) = 0 := rfl
      rw [h0, map_zero, map_zero]
    · exact hB_eq
  rw [Edec, map_add, map_add, ha, hb]

theorem part2 (M : Submonoid ℕ) (f : Localization M →+* (ℚ × ZMod 2)) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ((0 : ℚ), (1 : ZMod 2))
  obtain ⟨⟨a, s⟩, hxa⟩ := IsLocalization.mk'_surjective M x
  have hxa' : IsLocalization.mk' (Localization M) a s = x := hxa
  rw [← hxa'] at hx
  have h1 := congrArg f (IsLocalization.mk'_spec (Localization M) a s)
  rw [map_mul] at h1
  have hna : ∀ n : ℕ, f (algebraMap ℕ (Localization M) n) = ((n : ℕ) : ℚ × ZMod 2) :=
    fun n => eq_natCast (f.comp (algebraMap ℕ (Localization M))) n
  rw [hna, hna, hx] at h1
  have hfst := congrArg Prod.fst h1
  have hsnd := congrArg Prod.snd h1
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, zero_mul,
    one_mul] at hfst hsnd
  have ha0 : a = 0 := by exact_mod_cast hfst.symm
  have hu : IsUnit (f (algebraMap ℕ (Localization M) s)) :=
    (IsLocalization.map_units (Localization M) s).map f
  rw [hna] at hu
  have hu2 := (Prod.isUnit_iff.mp hu).2
  rw [Prod.snd_natCast, hsnd, ha0] at hu2
  simp at hu2

theorem part3 (M : Submonoid ℤ) (f : Localization M →+* (ℚ × ZMod 2)) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ((0 : ℚ), (1 : ZMod 2))
  obtain ⟨⟨a, s⟩, hxa⟩ := IsLocalization.mk'_surjective M x
  have hxa' : IsLocalization.mk' (Localization M) a s = x := hxa
  rw [← hxa'] at hx
  have h1 := congrArg f (IsLocalization.mk'_spec (Localization M) a s)
  rw [map_mul] at h1
  have hna : ∀ n : ℤ, f (algebraMap ℤ (Localization M) n) = ((n : ℤ) : ℚ × ZMod 2) :=
    fun n => eq_intCast (f.comp (algebraMap ℤ (Localization M))) n
  rw [hna, hna, hx] at h1
  have hfst := congrArg Prod.fst h1
  have hsnd := congrArg Prod.snd h1
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_intCast, Prod.snd_intCast, zero_mul,
    one_mul] at hfst hsnd
  have ha0 : a = 0 := by exact_mod_cast hfst.symm
  have hu : IsUnit (f (algebraMap ℤ (Localization M) s)) :=
    (IsLocalization.map_units (Localization M) s).map f
  rw [hna] at hu
  have hu2 := (Prod.isUnit_iff.mp hu).2
  rw [Prod.snd_intCast, hsnd, ha0] at hu2
  simp at hu2

end OMA.MO167844

theorem OMA.solution : type_of% @OMA.S_mo_167844.main := by
  exact ⟨fun S _ f g => OMA.MO167844.part1 S f g, fun M f => OMA.MO167844.part2 M f,
    fun M f => OMA.MO167844.part3 M f⟩
