import OMAStatements.S_mo_424653_c2
import Mathlib

namespace CT424653
open OMA.S_mo_424653_c2 IntermediateField Polynomial

section power
variable {K : Type} [Field K]

/-- If D^p ~ B^q with p, q coprime then D is, up to a constant, a q-th power. -/
lemma coprime_power {p q : ℕ} (hq : q ≠ 0) (h : Nat.Coprime p q) {B D : K[X]} (hD : D ≠ 0)
    (hBD : Associated (D ^ p) (B ^ q)) : ∃ E : K[X], Associated D (E ^ q) := by
  rcases Nat.lt_or_ge 1 q with h1 | h1
  · obtain ⟨i, -, hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime h h1
    obtain ⟨j, hj⟩ : ∃ j, p * i = q * j + 1 := ⟨p * i / q, by rw [← hi]; exact (Nat.div_add_mod _ _).symm⟩
    have h2 : Associated ((D ^ j) ^ q * D) ((B ^ i) ^ q) := by
      have := hBD.pow_pow (n := i)
      rw [← pow_mul, hj, ← pow_mul] at this
      rwa [← pow_mul, ← pow_mul, ← pow_succ, mul_comm j q, mul_comm i q]
    have h3 : D ^ j ∣ B ^ i :=
      (IsIntegrallyClosed.pow_dvd_pow_iff hq).1 ((Dvd.intro _ rfl).trans h2.dvd)
    obtain ⟨E, hE⟩ := h3
    refine ⟨E, ?_⟩
    rw [hE, mul_pow] at h2
    exact Associated.of_mul_left h2 (Associated.refl _) (pow_ne_zero _ (pow_ne_zero _ hD))
  · have : q = 1 := by omega
    subst this
    exact ⟨D, by rw [pow_one]⟩

lemma ineq1 {n m L : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hnm : ¬ (n = 2 ∧ m = 2)) (hL : 0 < L) (h1 : n ∣ L) (h2 : m ∣ L) :
    L * n + n * m + m * L ≤ m * L * n := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have ha : 0 < a := Nat.pos_of_mul_pos_left hL |> fun h => by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hL
    · exact h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; rw [hb] at hL; simp at hL
    · exact h
  -- divide by n: a n + m + m a ≤ m a n
  suffices a * n + m + m * a ≤ m * a * n by nlinarith
  by_cases hn2 : n = 2
  · subst hn2
    have hm3 : 3 ≤ m := by omega
    rcases Nat.lt_or_ge a 2 with h | h
    · have : a = 1 := by omega
      subst this
      exfalso
      have : m ∣ 2 := ⟨b, by omega⟩
      have := Nat.le_of_dvd (by omega) this
      omega
    · rcases Nat.lt_or_ge a 3 with h' | h'
      · have : a = 2 := by omega
        subst this
        have : m ∣ 4 := ⟨b, by omega⟩
        have h4 := Nat.le_of_dvd (by omega) this
        have : m ≠ 3 := by rintro rfl; omega
        omega
      · nlinarith [Nat.mul_le_mul h' hm3]
  · have hn3 : 3 ≤ n := by omega
    by_cases hm2 : m = 2
    · subst hm2
      rcases Nat.lt_or_ge a 2 with h | h
      · have : a = 1 := by omega
        subst this
        have : n ≠ 3 := by rintro rfl; omega
        omega
      · nlinarith [Nat.mul_le_mul h hn3]
    · have hm3 : 3 ≤ m := by omega
      have e1 : a * 9 ≤ a * (m * n) := Nat.mul_le_mul_left a (Nat.mul_le_mul hm3 hn3)
      have e2 : 3 * (a * n) ≤ m * a * n := by nlinarith [Nat.mul_le_mul_right (a * n) hm3]
      have e3 : 3 * (m * a) ≤ m * a * n := by nlinarith [Nat.mul_le_mul_left (m * a) hn3]
      have e4 : 3 * m ≤ m * a * n := by
        have : m * 3 ≤ m * (a * n) := Nat.mul_le_mul_left m (by nlinarith)
        nlinarith
      omega

/-- The curve has no nonconstant rational parametrisation. -/
lemma not_rational [IsAlgClosed K] {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hnm : ¬ (n = 2 ∧ m = 2))
    (hnK : (n : K) ≠ 0) (hmK : (m : K) ≠ 0) {A B C' D : K[X]} (hA : A ≠ 0) (hC : C' ≠ 0) (hD : D ≠ 0)
    (hAB : IsCoprime A B) (hCD : IsCoprime C' D)
    (h : A ^ n * D ^ m = B ^ n * (C' ^ m + D ^ m)) : C'.natDegree = 0 ∧ D.natDegree = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have h1 : B ^ n ∣ D ^ m := (hAB.symm.pow (m := n) (n := n)).dvd_of_dvd_mul_left ⟨_, h⟩
  have hc2 : IsCoprime (D ^ m) (C' ^ m + D ^ m) := by
    have := (hCD.symm.pow (m := m) (n := m))
    simpa using this.add_mul_left_right 1
  have h2 : D ^ m ∣ B ^ n := hc2.dvd_of_dvd_mul_right ⟨A ^ n, by rw [← h]; ring⟩
  have h3 : Associated (D ^ m) (B ^ n) := associated_of_dvd_dvd h2 h1
  set g := Nat.gcd m n with hg
  have hg0 : g ≠ 0 := by rw [hg]; exact (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  obtain ⟨m', hm'⟩ : g ∣ m := Nat.gcd_dvd_left _ _
  obtain ⟨n', hn'⟩ : g ∣ n := Nat.gcd_dvd_right _ _
  have hn'0 : n' ≠ 0 := by rintro rfl; simp at hn'; omega
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hm'; omega
  have hcop : Nat.Coprime m' n' := by
    have h5 : g * Nat.gcd m' n' = g := by rw [← Nat.gcd_mul_left, ← hm', ← hn']
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) (by rw [h5, mul_one])
  have h4 : Associated (D ^ m') (B ^ n') := by
    have e1 : D ^ m = (D ^ m') ^ g := by rw [← pow_mul, mul_comm m' g, ← hm']
    have e2 : B ^ n = (B ^ n') ^ g := by rw [← pow_mul, mul_comm n' g, ← hn']
    rw [e1, e2] at h3
    exact associated_of_dvd_dvd ((IsIntegrallyClosed.pow_dvd_pow_iff hg0).1 h3.dvd)
      ((IsIntegrallyClosed.pow_dvd_pow_iff hg0).1 h3.symm.dvd)
  obtain ⟨E, hE⟩ := coprime_power hn'0 hcop hD h4
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [zero_pow hn'0] at hE
    exact hD (hE.eq_zero_iff.2 rfl)
  -- constants
  obtain ⟨u, hu⟩ := h3
  obtain ⟨v, hv⟩ := hE
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  obtain ⟨d, hd, hdv⟩ := Polynomial.isUnit_iff.1 v.isUnit
  rw [← hcu] at hu
  rw [← hdv] at hv
  have hc0 := hc.ne_zero
  have hd0 := hd.ne_zero
  have h6 : A ^ n = C c * (C' ^ m + D ^ m) := by
    apply mul_right_cancel₀ (pow_ne_zero m hD)
    rw [h, ← hu]; ring
  have hL : (E ^ (n' * m)) = C (d ^ m) * D ^ m := by
    rw [pow_mul, ← hv]; simp [mul_pow, mul_comm]
  have hdvL : n ∣ n' * m := ⟨m', by rw [hm', hn']; ring⟩
  have heq : C c * C' ^ m + C (c * (d ^ m)⁻¹) * E ^ (n' * m) + C (-1) * A ^ n = 0 := by
    have : C ((d ^ m)⁻¹) * C (d ^ m) = (1 : K[X]) := by
      rw [← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hd0), C_1]
    rw [h6, hL, C_mul, C_neg, C_1]
    linear_combination (C c * D ^ m) * this
  have hcE : IsCoprime C' E := by
    refine hCD.of_isCoprime_of_dvd_right ?_
    have : E ∣ D * C d := by rw [hv]; exact dvd_pow_self _ hn'0
    exact (hd.map C).dvd_mul_right.1 this
  have hn'K : (n' : K) ≠ 0 := by
    intro h0; apply hnK; rw [hn']; push_cast; rw [h0, mul_zero]
  have key := Polynomial.flt_catalan (k := K) (p := m) (q := n' * m) (r := n) hm0 (mul_ne_zero hn'0 hm0) hn0
    (ineq1 hn hm hnm (Nat.pos_of_ne_zero (mul_ne_zero hn'0 hm0)) hdvL (Dvd.intro_left _ rfl))
    hmK (by push_cast; exact mul_ne_zero hn'K hmK) hnK hC hE0 hA hcE hc0
    (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hd0))) (by simp) heq
  refine ⟨key.1, ?_⟩
  have h7 := congrArg natDegree hv
  rw [natDegree_mul_C hd0, natDegree_pow, key.2.1, mul_zero] at h7
  exact h7

end power

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

/-- Adjoining an N-th root gives a cyclic cover of degree at most N. -/
lemma kummer {x y : F} {N : ℕ} (hx : Transcendental K x) (hN : (N : K) ≠ 0) (hy : y ≠ 0) (a : K⟮x⟯)
    (ha : algebraMap K⟮x⟯ F a = y ^ N) (htop : adjoin K⟮x⟯ {y} = ⊤) :
    ∃ d ≤ N, IsCyclicCover K F x d := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : NeZero N := ⟨hN0⟩
  have : NeZero (N : K) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K N
  have hζF := hζ.map_of_injective (algebraMap K F).injective
  have hNE : (N : K⟮x⟯) ≠ 0 := by
    have := (map_ne_zero (algebraMap K K⟮x⟯)).2 hN
    simpa using this
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact pow_ne_zero N hy ha.symm
  have hroot : aeval y (X ^ N - C a : K⟮x⟯[X]) = 0 := by simp [ha]
  have hp0 : (X ^ N - C a : K⟮x⟯[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN0) a
  have hsf : (X ^ N - C a : K⟮x⟯[X]).IsSplittingField K⟮x⟯ F := by
    rw [isSplittingField_iff_intermediateField]
    constructor
    · rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot hζF ha.symm
    · rw [eq_top_iff, ← htop]
      apply adjoin.mono
      rw [Set.singleton_subset_iff, mem_rootSet_of_ne hp0]
      exact hroot
  have hfd : FiniteDimensional K⟮x⟯ F := Polynomial.IsSplittingField.finiteDimensional F (X ^ N - C a)
  have hgal : IsGalois K⟮x⟯ F := IsGalois.of_separable_splitting_field (separable_X_pow_sub_C a hNE ha0)
  refine ⟨Module.finrank K⟮x⟯ F, ?_, hx, hfd, hgal, ?_, rfl⟩
  · have hint : IsIntegral K⟮x⟯ y := IsIntegral.of_finite _ _
    rw [← finrank_top', ← htop, adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ hroot) hp0).trans (natDegree_X_pow_sub_C).le
  · have hpow : ∀ σ : F ≃ₐ[K⟮x⟯] F, (σ y / y) ^ N = 1 := by
      intro σ
      rw [div_pow, ← map_pow, ← ha, AlgEquiv.commutes, ha, div_self (pow_ne_zero _ hy)]
    have hfix : ∀ σ τ : F ≃ₐ[K⟮x⟯] F, σ (τ y / y) = τ y / y := by
      intro σ τ
      obtain ⟨i, -, hi⟩ := hζF.eq_pow_of_pow_eq_one (hpow τ)
      rw [← hi, ← map_pow, IsScalarTower.algebraMap_apply K K⟮x⟯ F, AlgEquiv.commutes]
    let f : (F ≃ₐ[K⟮x⟯] F) →* F :=
      { toFun := fun σ => σ y / y
        map_one' := by simp [hy]
        map_mul' := by
          intro σ τ
          have h1 := hfix σ τ
          have h2 : σ (τ y) = (τ y / y) * σ y := by
            rw [← h1, ← map_mul, div_mul_cancel₀ _ hy]
          rw [AlgEquiv.mul_apply, h2]; ring }
    refine isCyclic_of_injective_ringHom f fun σ τ hστ => ?_
    have h1 : σ y = τ y := by
      have : σ y / y = τ y / y := hστ
      rwa [div_left_inj' hy] at this
    ext z
    have hz : z ∈ adjoin K⟮x⟯ {y} := htop ▸ mem_top
    induction hz using adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff] at hz; subst hz; exact h1
    | algebraMap c => rw [σ.commutes, τ.commutes]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

lemma gamma_le {x y : F} {N : ℕ} (hx : Transcendental K x) (hN : (N : K) ≠ 0) (hy : y ≠ 0) (a : K⟮x⟯)
    (ha : algebraMap K⟮x⟯ F a = y ^ N) (htop : adjoin K⟮x⟯ {y} = ⊤) : gammaC K F ≤ N := by
  obtain ⟨d, hd, h⟩ := kummer hx hN hy a ha htop
  exact (Nat.sInf_le (show d ∈ {d | ∃ x : F, IsCyclicCover K F x d} from ⟨x, h⟩)).trans hd

lemma gen_top {s t : F} (h : adjoin K {s, t} = ⊤) (x y : F) (hs : s ∈ adjoin K⟮x⟯ {y}) (ht : t ∈ adjoin K⟮x⟯ {y}) :
    adjoin K⟮x⟯ {y} = ⊤ := by
  have h1 : adjoin K {s, t} ≤ (adjoin K⟮x⟯ {y}).restrictScalars K := by
    rw [adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact hs
    · exact ht
  rw [h] at h1
  rw [eq_top_iff]
  exact fun z _ => h1 (mem_top : z ∈ (⊤ : IntermediateField K F))

lemma base_mem {x y z : F} (hz : z ∈ K⟮x⟯) : z ∈ adjoin K⟮x⟯ {y} :=
  (adjoin K⟮x⟯ {y}).algebraMap_mem ⟨z, hz⟩

lemma frac (x z : F) (h : z ∈ K⟮x⟯) (hx : Transcendental K x) :
    ∃ A B : K[X], B ≠ 0 ∧ IsCoprime A B ∧ z * aeval x B = aeval x A := by
  obtain ⟨r, q, hrq⟩ := (mem_adjoin_simple_iff K z).1 h
  by_cases hq : q = 0
  · exact ⟨0, 1, one_ne_zero, isCoprime_zero_left.2 isUnit_one, by simp [hrq, hq]⟩
  · classical
    let _ : GCDMonoid K[X] := EuclideanDomain.gcdMonoid K[X]
    have hco := isCoprime_div_gcd_div_gcd (p := r) (q := q) hq
    have hr' := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hq) (gcd_dvd_left r q)
    have hq' := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hq) (gcd_dvd_right r q)
    have hB0 : q / gcd r q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq'; exact hq hq'.symm
    refine ⟨r / gcd r q, q / gcd r q, hB0, hco, ?_⟩
    have hne : ∀ p : K[X], p ≠ 0 → aeval x p ≠ 0 := fun p hp h0 =>
      hp ((transcendental_iff.1 hx) p h0)
    have h1 := congrArg (aeval x) hr'
    have h2 := congrArg (aeval x) hq'
    rw [map_mul] at h1 h2
    rw [hrq, ← h1, ← h2]
    have h3 := hne _ (gcd_ne_zero_of_right hq : gcd r q ≠ 0)
    have h4 := hne _ hB0
    field_simp

lemma alg_mem (c : K) (x : F) : algebraMap K F c ∈ K⟮x⟯ := (K⟮x⟯).algebraMap_mem c

lemma self_mem (x : F) : x ∈ K⟮x⟯ := mem_adjoin_simple_self K x

end CT424653

open OMA.S_mo_424653_c2 CT424653 IntermediateField Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_424653_c2.main := by
  intro K F _ _ _ _ n m s t hn hm hnK hmK hF
  obtain ⟨heq, htr, hgen⟩ := hF
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hs : Transcendental K s := by
    intro h
    apply htr
    have h1 : IsAlgebraic K (t ^ m) := by
      rw [eq_sub_of_add_eq heq.symm]; exact (h.pow n).sub isAlgebraic_one
    exact h1.of_pow (Nat.pos_of_ne_zero hm0)
  have ne0 : ∀ z : F, Transcendental K z → z ≠ 0 := by
    rintro z hz rfl; exact hz isAlgebraic_zero
  have hself : ∀ x y : F, y ∈ adjoin K⟮x⟯ {y} := fun x y => mem_adjoin_simple_self _ y
  -- the two projections
  have hleN : ∃ d ≤ n, IsCyclicCover K F t d :=
    kummer (y := s) htr hnK (ne0 s hs) ⟨t ^ m + 1, add_mem (pow_mem (self_mem t) m) (one_mem _)⟩ heq.symm
      (gen_top hgen t s (hself t s) (base_mem (self_mem t)))
  have hleM : gammaC K F ≤ m := by
    refine gamma_le (y := t) hs hmK (ne0 t htr) ⟨s ^ n - 1, sub_mem (pow_mem (self_mem s) n) (one_mem _)⟩ ?_
      (gen_top hgen s t (base_mem (self_mem s)) (hself s t))
    change s ^ n - 1 = t ^ m
    rw [heq]; ring
  obtain ⟨d, hd, hcov⟩ := hleN
  have hne : {d | ∃ x : F, IsCyclicCover K F x d}.Nonempty := ⟨d, t, hcov⟩
  have hmem : ∃ x : F, IsCyclicCover K F x (gammaC K F) := Nat.sInf_mem hne
  have hle : gammaC K F ≤ min n m :=
    le_min ((Nat.sInf_le (show d ∈ {d | ∃ x : F, IsCyclicCover K F x d} from ⟨t, hcov⟩)).trans hd) hleM
  have hpos : 1 ≤ gammaC K F := by
    obtain ⟨x, -, hfd, -, -, hx⟩ := hmem
    rw [← hx]; exact Module.finrank_pos
  have hone : gammaC K F = 1 ↔ n = 2 ∧ m = 2 := by
    constructor
    · intro h1
      by_contra hnm
      obtain ⟨x, hx, hfd, -, -, hfr⟩ := hmem
      rw [h1] at hfr
      have hall : ∀ z : F, z ∈ K⟮x⟯ := by
        intro z
        have h2 := (bot_eq_top_iff_finrank_eq_one (F := K⟮x⟯) (E := F)).2 hfr
        have h3 : z ∈ (⊥ : IntermediateField K⟮x⟯ F) := h2 ▸ mem_top
        obtain ⟨c, hc⟩ := mem_bot.1 h3
        rw [← hc]; exact c.2
      obtain ⟨A, B, hB, hAB, h2⟩ := frac x s (hall s) hx
      obtain ⟨C', D, hD, hCD, h3⟩ := frac x t (hall t) hx
      have hinj := transcendental_iff_injective.1 hx
      have hne : ∀ p : K[X], p ≠ 0 → aeval x p ≠ 0 := fun p hp h0 => hp (hinj (by rw [h0, map_zero]))
      have hA : A ≠ 0 := by
        rintro rfl
        rw [map_zero] at h2
        exact mul_ne_zero (ne0 s hs) (hne B hB) h2
      have hC : C' ≠ 0 := by
        rintro rfl
        rw [map_zero] at h3
        exact mul_ne_zero (ne0 t htr) (hne D hD) h3
      have h4 : A ^ n * D ^ m = B ^ n * (C' ^ m + D ^ m) := by
        apply hinj
        simp only [map_mul, map_add, map_pow, ← h2, ← h3]
        rw [mul_pow, heq]; ring
      obtain ⟨h5, h6⟩ := not_rational hn hm hnm hnK hmK hA hC hD hAB hCD h4
      rw [eq_C_of_natDegree_eq_zero h5, eq_C_of_natDegree_eq_zero h6] at h3
      rw [eq_C_of_natDegree_eq_zero h6] at hD
      have h7 := hne _ hD
      rw [aeval_C] at h3 h7
      apply htr
      rw [eq_div_of_mul_eq h7 h3, aeval_C]
      exact isAlgebraic_algebraMap _ |>.mul (isAlgebraic_algebraMap _).inv |> fun h => by
        rw [div_eq_mul_inv]; exact h
    · rintro ⟨rfl, rfl⟩
      have h2K : (2 : K) ≠ 0 := by simpa using hnK
      have h2F : (2 : F) ≠ 0 := by
        rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 h2K
      have h1 : (s + t) * (s - t) = 1 := by linear_combination heq
      have hx0 : s + t ≠ 0 := left_ne_zero_of_mul_eq_one h1
      have hst : s - t = (s + t)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
      have hx : Transcendental K (s + t) := by
        intro h
        apply hs
        have : s = algebraMap K F (2⁻¹) * ((s + t) + (s + t)⁻¹) := by
          rw [← hst, map_inv₀, map_ofNat]; field_simp; ring
        rw [this]
        exact (isAlgebraic_algebraMap _).mul (h.add h.inv)
      have m1 : s ∈ K⟮s + t⟯ := by
        have : s = algebraMap K F (2⁻¹) * ((s + t) + (s + t)⁻¹) := by
          rw [← hst, map_inv₀, map_ofNat]; field_simp; ring
        have h5 := mul_mem (alg_mem (2⁻¹ : K) (s + t)) (add_mem (self_mem (K := K) (s + t)) (inv_mem (self_mem (s + t))))
        rwa [← this] at h5
      have m2 : t ∈ K⟮s + t⟯ := by
        have h5 := sub_mem (self_mem (K := K) (s + t)) m1
        rwa [add_sub_cancel_left] at h5
      exact le_antisymm (gamma_le (y := 1) (N := 1) hx (by simp) one_ne_zero 1 (by simp)
        (gen_top hgen _ _ (base_mem m1) (base_mem m2))) hpos
  refine ⟨hmem, hle, hone, ?_, ?_⟩
  · intro h2
    rw [h2] at hle ⊢
    rw [← hone]; omega
  · rintro rfl rfl h2K
    have h3K : (3 : K) ≠ 0 := by simpa using hnK
    have h2F : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 h2K
    have h3F : (3 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 3]; exact (_root_.map_ne_zero _).2 h3K
    have h1 : (s - t) * ((s - t) ^ 2 + 3 * (s * t)) = 1 := by linear_combination heq
    have hx0 : s - t ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have hy2 : (s + t) ^ 2 = (s - t) ^ 2 + algebraMap K F (4 * 3⁻¹) * ((s - t)⁻¹ - (s - t) ^ 2) := by
      have h5 : (s - t)⁻¹ = (s - t) ^ 2 + 3 * (s * t) := inv_eq_of_mul_eq_one_right h1
      rw [h5, map_mul, map_inv₀, map_ofNat, map_ofNat]; field_simp; ring
    have hs2 : s = algebraMap K F (2⁻¹) * ((s - t) + (s + t)) := by
      rw [map_inv₀, map_ofNat]; field_simp; ring
    have hx : Transcendental K (s - t) := by
      intro h
      apply hs
      have h5 : IsAlgebraic K ((s + t) ^ 2) := by
        rw [hy2]
        exact (h.pow 2).add ((isAlgebraic_algebraMap _).mul (h.inv.sub (h.pow 2)))
      rw [hs2]
      exact (isAlgebraic_algebraMap _).mul (h.add (h5.of_pow two_pos))
    have hy0 : s + t ≠ 0 := by
      intro h0
      apply hs
      have h5 : t = -s := by linear_combination h0
      have h6 : s ^ 3 = algebraMap K F (2⁻¹) := by
        rw [map_inv₀, map_ofNat]; field_simp
        rw [h5] at heq; linear_combination heq
      have : IsAlgebraic K (s ^ 3) := h6 ▸ isAlgebraic_algebraMap _
      exact this.of_pow (by norm_num)
    have hmemy : (s - t) ^ 2 + algebraMap K F (4 * 3⁻¹) * ((s - t)⁻¹ - (s - t) ^ 2) ∈ K⟮s - t⟯ :=
      add_mem (pow_mem (self_mem _) 2) (mul_mem (alg_mem _ _)
        (sub_mem (inv_mem (self_mem _)) (pow_mem (self_mem _) 2)))
    have ms : s ∈ adjoin K⟮s - t⟯ {s + t} := by
      have h5 := mul_mem (base_mem (y := s + t) (alg_mem (2⁻¹ : K) (s - t)))
        (add_mem (base_mem (self_mem (K := K) (s - t))) (hself (s - t) (s + t)))
      rwa [← hs2] at h5
    have mt : t ∈ adjoin K⟮s - t⟯ {s + t} := by
      have h5 := sub_mem (hself (s - t) (s + t)) ms
      rwa [add_sub_cancel_left] at h5
    have h6 : gammaC K F ≤ 2 := gamma_le (y := s + t) hx (by simpa using h2K) hy0 ⟨_, hmemy⟩ hy2.symm
      (gen_top hgen _ _ ms mt)
    have h7 : gammaC K F ≠ 1 := by rw [Ne, hone]; omega
    omega
