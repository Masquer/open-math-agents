import OMAStatements.S_mo_415945_c2
import Mathlib

namespace P415945
open OMA.S_mo_415945_c2 NumberField

/-- complex conjugation as a `ℚ`-automorphism of `ℂ` -/
noncomputable def cc : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

theorem cc_apply (z : ℂ) : cc z = (starRingEnd ℂ) z := rfl

theorem isReal_iff' {L : Type} [Field L] (φ : L →+* ℂ) :
    ComplexEmbedding.IsReal φ ↔ ∀ x, cc (φ x) = φ x := by
  rw [ComplexEmbedding.isReal_iff]
  exact ⟨fun h x => RingHom.congr_fun h x, fun h => RingHom.ext h⟩

theorem odd_real (G : Type) [Group G] [Finite G] (hG : Odd (Nat.card G)) : AllReal G := by
  rintro L _ _ ⟨_, ⟨e⟩⟩
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, isReal_iff']
  let φ : L →+* ℂ := v.embedding
  letI : Algebra L ℂ := φ.toAlgebra
  haveI : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun q => by simp
  let c : L ≃ₐ[ℚ] L := AlgEquiv.restrictNormalHom L cc
  have hc : ∀ x, φ (c x) = cc (φ x) := fun x => AlgEquiv.restrictNormal_commutes cc L x
  have h2 : c ^ 2 = 1 := by
    have : cc ^ 2 = 1 := by
      ext z
      change cc (cc z) = z
      simp [cc_apply]
    change (AlgEquiv.restrictNormalHom L cc) ^ 2 = 1
    rw [← map_pow, this, map_one]
  have h1 : c = 1 := by
    have hodd : Odd (Nat.card (L ≃ₐ[ℚ] L)) := by rwa [Nat.card_congr e.toEquiv]
    have a : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have b : orderOf c ∣ Nat.card (L ≃ₐ[ℚ] L) := orderOf_dvd_natCard c
    have := Nat.dvd_gcd a b
    rw [(Nat.coprime_two_left.2 hodd).gcd_eq_one] at this
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 this)
  intro x
  have := hc x
  rw [h1] at this
  exact this.symm

theorem dich (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : ¬ IsTotallyReal L) :
    IsTotallyComplex L := by
  rw [isTotallyReal_iff] at h
  push Not at h
  obtain ⟨w, hw⟩ := h
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  obtain ⟨s, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := ℚ) (w := v) (w' := w) (Subsingleton.elim _ _)
  exact hw (InfinitePlace.isReal_smul_iff.2 hv)

section twist
variable {E : Type} [Field E] [Algebra ℚ E]

theorem sq_root {i : E} (hi : i * i = -1) (s : E ≃ₐ[ℚ] E) : s i = i ∨ s i = -i := by
  have : s i * s i = i * i := by rw [← map_mul, hi, map_neg, map_one]
  exact mul_self_eq_mul_self_iff.1 this

open Classical in
/-- the sign of an automorphism on `i`, with values in `{1, t}` -/
noncomputable def chi {G : Type} [Group G] {i : E} (hi : i * i = -1) (hne : i ≠ -i) {t : G} (ht : t * t = 1) :
    (E ≃ₐ[ℚ] E) →* G where
  toFun s := if s i = i then 1 else t
  map_one' := by simp
  map_mul' s u := by
    change (if s (u i) = i then 1 else t) = _
    rcases sq_root hi s with h | h <;> rcases sq_root hi u with h' | h' <;>
      simp [h, h', hne.symm, ht]
end twist

theorem twist (G : Type) [Group G] [Finite G] (t : G) (htc : t ∈ Subgroup.center G) (ht : orderOf t = 2)
    (hR : Realized G) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), HasGroup G L ∧ IsTotallyComplex L := by
  obtain ⟨L, _, _, hG, ⟨e⟩⟩ := hR
  by_cases hreal : IsTotallyReal L
  swap
  · exact ⟨L, inferInstance, inferInstance, ⟨hG, ⟨e⟩⟩, dich L hreal⟩
  have ht2 : t * t = 1 := by rw [← sq, ← ht, pow_orderOf_eq_one]
  have ht1 : t ≠ 1 := by rintro rfl; simp at ht
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  haveI : FiniteDimensional ℚ φ.fieldRange := (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
  have hN1 : @Normal ℚ φ.fieldRange _ _ (IntermediateField.algebra' _) := Normal.of_algEquiv (AlgEquiv.ofInjectiveField φ)
  let f : Polynomial ℚ := Polynomial.X ^ 2 + 1
  have hf0 : f ≠ 0 := (by unfold f; monicity! : f.Monic).ne_zero
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have hs : @Polynomial.IsSplittingField ℚ K _ _ (IntermediateField.algebra' _) f := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional ℚ K := @Polynomial.IsSplittingField.finiteDimensional ℚ K _ _ (IntermediateField.algebra' _) f hs
  have hN2 : @Normal ℚ K _ _ (IntermediateField.algebra' _) := @Normal.of_isSplittingField ℚ _ K _ (IntermediateField.algebra' _) f hs
  let E : IntermediateField ℚ ℂ := φ.fieldRange ⊔ K
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  haveI : Normal ℚ E := @IntermediateField.normal_sup _ _ _ _ _ _ _ hN1 hN2
  haveI : IsGalois ℚ E := {}
  have hφE : ∀ x, φ x ∈ E := fun x => (le_sup_left : φ.fieldRange ≤ E) ⟨x, rfl⟩
  have hIE : Complex.I ∈ E := (le_sup_right : K ≤ E) (IntermediateField.subset_adjoin ℚ _
    (by rw [Polynomial.mem_rootSet]; exact ⟨hf0, by simp [f]⟩))
  let φ' : L →ₐ[ℚ] E := φ.codRestrict E.toSubalgebra hφE
  letI : Algebra L E := φ'.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ L E := IsScalarTower.of_algebraMap_eq fun q => (φ'.commutes q).symm
  let i : E := ⟨Complex.I, hIE⟩
  have hi : i * i = -1 := Subtype.ext (by simp [i])
  have hne : i ≠ -i := by
    intro h
    have h1 : Complex.I = -Complex.I := congrArg Subtype.val h
    have := congrArg Complex.im h1
    norm_num at this
  -- conjugation on `E`
  let c : E ≃ₐ[ℚ] E := AlgEquiv.restrictNormalHom E cc
  have hc : ∀ x : E, ((c x : E) : ℂ) = cc x := fun x => AlgEquiv.restrictNormal_commutes cc E x
  let res : (E ≃ₐ[ℚ] E) →* G := e.toMonoidHom.comp (AlgEquiv.restrictNormalHom L)
  have hres : Function.Surjective res := e.surjective.comp (AlgEquiv.restrictNormalHom_surjective E)
  have hresc : res c = 1 := by
    have : AlgEquiv.restrictNormalHom L c = 1 := by
      ext x
      apply φ'.injective
      have h1 : φ' (AlgEquiv.restrictNormalHom L c x) = c (φ' x) := AlgEquiv.restrictNormal_commutes c L x
      refine h1.trans ?_
      apply Subtype.ext
      rw [hc]
      exact (isReal_iff' φ.toRingHom).1 (IsTotallyReal.complexEmbedding_isReal _) x
    change e _ = 1
    rw [this, map_one]
  let χ := chi (i := i) hi hne ht2
  have hχ : ∀ s, χ s = 1 ∨ χ s = t := fun s => by
    by_cases h : s i = i
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  have hχc : χ c = t := by
    have : c i ≠ i := by
      intro h
      have h1 := congrArg Subtype.val h
      rw [hc] at h1
      change (starRingEnd ℂ) Complex.I = Complex.I at h1
      have := congrArg Complex.im h1
      norm_num at this
    exact if_neg this
  have hcomm : ∀ s g, χ s * g = g * χ s := by
    intro s g
    rcases hχ s with h | h
    · rw [h]; simp
    · rw [h]; exact (Subgroup.mem_center_iff.1 htc g).symm
  let π : (E ≃ₐ[ℚ] E) →* G :=
    { toFun := fun s => res s * χ s
      map_one' := by simp
      map_mul' := fun s u => by
        rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (res u), ← mul_assoc (χ s), hcomm s (res u)] }
  have hπ : Function.Surjective π := by
    intro g
    obtain ⟨s, hs⟩ := hres g
    rcases hχ s with h | h
    · exact ⟨s, by change res s * χ s = g; rw [hs, h, mul_one]⟩
    · refine ⟨s * c, ?_⟩
      change res (s * c) * χ (s * c) = g
      rw [map_mul, map_mul, hresc, hχc, h, ht2, hs, mul_one, mul_one]
  let F := IntermediateField.fixedField π.ker
  haveI : NumberField F := ⟨⟩
  haveI : IsGalois ℚ F := IsGalois.of_fixedField_normal_subgroup π.ker
  refine ⟨F, inferInstance, inferInstance, ⟨inferInstance,
    ⟨(IsGalois.normalAutEquivQuotient π.ker).symm.trans (QuotientGroup.quotientKerEquivOfSurjective π hπ)⟩⟩,
    dich F fun hF => ?_⟩
  have hmem : c ∈ IntermediateField.fixingSubgroup F := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    rw [hc]
    exact (isReal_iff' ((algebraMap E ℂ).comp (algebraMap F E))).1
      (IsTotallyReal.complexEmbedding_isReal _) ⟨x, hx⟩
  rw [IntermediateField.fixingSubgroup_fixedField] at hmem
  have : res c * χ c = 1 := hmem
  rw [hresc, hχc, one_mul] at this
  exact ht1 this

theorem invol (G : Type) [Group G] [Finite G] (h : (∀ a b : G, a * b = b * a) ∨ IsPGroup 2 G)
    (he : ¬ Odd (Nat.card G)) : ∃ t ∈ Subgroup.center G, orderOf t = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∣ Nat.card G := (Nat.not_odd_iff_even.1 he).two_dvd
  rcases h with h | h
  · obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h2
    exact ⟨t, Subgroup.mem_center_iff.2 fun g => h g t, ht⟩
  · haveI : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial]
      exact lt_of_lt_of_le one_lt_two (Nat.le_of_dvd Nat.card_pos h2)
    haveI := h.center_nontrivial
    have h3 : 2 ∣ Nat.card (Subgroup.center G) := by
      obtain ⟨n, hn, hcard⟩ := (h.to_subgroup (Subgroup.center G)).nontrivial_iff_card.1 inferInstance
      rw [hcard]; exact dvd_pow_self 2 hn.ne'
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h3
    exact ⟨t, t.2, by rw [Subgroup.orderOf_coe, ht]⟩

end P415945

theorem OMA.solution : type_of% @OMA.S_mo_415945_c2.main := by
  intro G _ _
  refine ⟨P415945.odd_real G, fun ⟨t, h, h'⟩ hR => P415945.twist G t h h' hR, fun h hR =>
    ⟨fun hA => ?_, P415945.odd_real G⟩⟩
  by_contra ho
  obtain ⟨t, h1, h2⟩ := P415945.invol G h ho
  obtain ⟨L, _, _, hL, hC⟩ := P415945.twist G t h1 h2 hR
  have hr := hA L hL
  obtain ⟨v⟩ : Nonempty (NumberField.InfinitePlace L) := inferInstance
  exact NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (hC.isComplex v) (hr.isReal v)
