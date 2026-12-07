import OMAStatements.S_mo_270821
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_270821.main := by
  intro K _ _ _ _ a r hr φ
  classical
  have hsub : ∀ x y : K, ‖x - y‖ ≤ max ‖x‖ ‖y‖ := fun x y => by
    have h := IsUltrametricDist.norm_add_le_max x (-y)
    rwa [norm_neg, ← sub_eq_add_neg] at h
  have hEv : ∀ (s : Multiset K) (t : K),
      ‖((s.map (fun β => (X - C β : K[X]))).prod).eval t‖ = (s.map (fun β => ‖t - β‖)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro t; simp
    | cons β s ih =>
      intro t
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul, ih]
      simp
  have hmono : ∀ (s : Multiset K) (f g : K → ℝ), (∀ β ∈ s, 0 ≤ f β) → (∀ β ∈ s, f β ≤ g β) →
      (s.map f).prod ≤ (s.map g).prod := by
    intro s f g
    induction s using Multiset.induction_on with
    | empty => intro _ _; simp
    | cons β s ih =>
      intro h0 hle
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have h0' : ∀ β' ∈ s, 0 ≤ f β' := fun β' hβ' => h0 β' (Multiset.mem_cons_of_mem hβ')
      have hle' : ∀ β' ∈ s, f β' ≤ g β' := fun β' hβ' => hle β' (Multiset.mem_cons_of_mem hβ')
      have hpos : 0 ≤ (s.map f).prod := Multiset.prod_nonneg (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
        exact h0' z hz)
      exact mul_le_mul (hle β (Multiset.mem_cons_self β s)) (ih h0' hle') hpos
        ((h0 β (Multiset.mem_cons_self β s)).trans (hle β (Multiset.mem_cons_self β s)))
  have F2 : ∀ (ρ : ℝ), 0 ≤ ρ → ∀ (s : Multiset K) (i : ℕ),
      ‖((s.map (fun β => (X - C β : K[X]))).prod).coeff i‖ * ρ ^ i
        ≤ (s.map (fun β => max ρ ‖β‖)).prod := by
    intro ρ hρ s
    induction s using Multiset.induction_on with
    | empty =>
      intro i
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp
      · simp [Polynomial.coeff_one, h.ne']
    | cons β s ih =>
      intro i
      have hG : 0 ≤ (s.map (fun β => max ρ ‖β‖)).prod :=
        Multiset.prod_nonneg (fun x hx => by
          obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
          exact le_max_of_le_left hρ)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        have h0 := ih 0
        rw [pow_zero, mul_one] at h0 ⊢
        rw [Polynomial.mul_coeff_zero, norm_mul]
        have hb : ‖(X - C β : K[X]).coeff 0‖ = ‖β‖ := by simp
        rw [hb]
        exact mul_le_mul (le_max_right _ _) h0 (norm_nonneg _) (le_max_of_le_left hρ)
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have h1 := ih k
        have h2 := ih (k + 1)
        rw [Polynomial.coeff_X_sub_C_mul]
        rcases le_max_iff.1 (hsub (((s.map (fun β => (X - C β : K[X]))).prod).coeff k)
          (β * ((s.map (fun β => (X - C β : K[X]))).prod).coeff (k + 1))) with h | h
        · calc _ ≤ ‖((s.map (fun β => (X - C β : K[X]))).prod).coeff k‖ * ρ ^ (k + 1) :=
                mul_le_mul_of_nonneg_right h (pow_nonneg hρ _)
            _ = (‖((s.map (fun β => (X - C β : K[X]))).prod).coeff k‖ * ρ ^ k) * ρ := by ring
            _ ≤ (s.map (fun β => max ρ ‖β‖)).prod * max ρ ‖β‖ :=
                mul_le_mul h1 (le_max_left _ _) hρ hG
            _ = max ρ ‖β‖ * (s.map (fun β => max ρ ‖β‖)).prod := mul_comm _ _
        · calc _ ≤ ‖β * ((s.map (fun β => (X - C β : K[X]))).prod).coeff (k + 1)‖ * ρ ^ (k + 1) :=
                mul_le_mul_of_nonneg_right h (pow_nonneg hρ _)
            _ = ‖β‖ * (‖((s.map (fun β => (X - C β : K[X]))).prod).coeff (k + 1)‖ * ρ ^ (k + 1)) := by
                rw [norm_mul]; ring
            _ ≤ max ρ ‖β‖ * (s.map (fun β => max ρ ‖β‖)).prod :=
                mul_le_mul (le_max_right _ _) h2
                  (mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)) (le_max_of_le_left hρ)
  rcases Nat.eq_zero_or_pos φ.natDegree with hdeg | hdeg
  · have hev : ∀ x : K, φ.eval x = φ.coeff 0 := fun x => by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C]
    have himg : φ.eval '' Metric.closedBall a r = Metric.closedBall (φ.coeff 0) 0 := by
      rw [Metric.closedBall_zero]
      ext y
      constructor
      · rintro ⟨x, -, rfl⟩
        exact hev x
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨a, Metric.mem_closedBall_self hr, by rw [hy]; exact hev a⟩
    refine ⟨φ.coeff 0, 0, le_rfl, himg, fun B _ => ⟨∅, by simp, fun h => absurd h (by omega), ?_⟩⟩
    have e1 : (⋃ a' ∈ (∅ : Finset K), Metric.ball a' r) = ∅ := by simp
    have e2 : (⋃ b' ∈ B, Metric.ball b' (0 : ℝ)) = ∅ := by simp
    rw [e1, e2, Set.diff_empty, Set.diff_empty]
    exact himg
  rcases hr.eq_or_lt with hr0 | hr0
  · subst hr0
    refine ⟨φ.eval a, 0, le_rfl,
      by rw [Metric.closedBall_zero, Metric.closedBall_zero, Set.image_singleton],
      fun B _ => ⟨{a}, by simp, fun _ _ => Finset.singleton_nonempty a, ?_⟩⟩
    have e1 : (⋃ a' ∈ ({a} : Finset K), Metric.ball a' (0 : ℝ)) = ∅ := by simp
    have e2 : (⋃ b' ∈ B, Metric.ball b' (0 : ℝ)) = ∅ := by simp
    rw [e1, e2, Set.diff_empty, Set.diff_empty, Metric.closedBall_zero, Metric.closedBall_zero,
      Set.image_singleton]
  have hrne : r ≠ 0 := hr0.ne'
  obtain ⟨T, hT⟩ : ∃ T : K[X], T = Polynomial.taylor a φ := ⟨_, rfl⟩
  have hTev : ∀ t : K, T.eval t = φ.eval (t + a) := fun t => by
    rw [hT]; exact Polynomial.taylor_eval a φ t
  have hTd : T.natDegree = φ.natDegree := by rw [hT]; exact Polynomial.natDegree_taylor φ a
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hTd
    omega
  obtain ⟨i0, hi0mem, hi0max⟩ := Finset.exists_max_image (Finset.Icc 1 φ.natDegree)
    (fun i => ‖T.coeff i‖ * r ^ i) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hdeg⟩⟩
  have hi0 : 1 ≤ i0 := (Finset.mem_Icc.1 hi0mem).1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ‖T.coeff i0‖ * r ^ i0 := ⟨_, rfl⟩
  have hcoef : ∀ i, 1 ≤ i → ‖T.coeff i‖ * r ^ i ≤ R := by
    intro i hi
    rw [hR]
    by_cases hid : i ≤ φ.natDegree
    · exact hi0max i (Finset.mem_Icc.2 ⟨hi, hid⟩)
    · have hz : T.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  have hRpos : 0 < R := by
    have hlc : T.coeff T.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hT0
    rw [hTd] at hlc
    have h1 := hcoef φ.natDegree hdeg
    have hpos : 0 < ‖T.coeff φ.natDegree‖ * r ^ φ.natDegree :=
      mul_pos (norm_pos_iff.2 hlc) (pow_pos hr0 _)
    linarith
  have F1 : ∀ u v : K, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖T.eval u - T.eval v‖ * r ≤ R * ‖u - v‖ := by
    intro u v hu hv
    have hsum : T.eval u - T.eval v
        = ∑ i ∈ Finset.range (T.natDegree + 1), T.coeff i * (u ^ i - v ^ i) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hCnn : 0 ≤ R * ‖u - v‖ / r := div_nonneg (mul_nonneg hRpos.le (norm_nonneg _)) hr
    have hb : ‖T.eval u - T.eval v‖ ≤ R * ‖u - v‖ / r := by
      rw [hsum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hCnn ?_
      intro i _
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [pow_zero, pow_zero, sub_self, mul_zero, norm_zero]
        exact hCnn
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have hg : u ^ (k + 1) - v ^ (k + 1)
            = (∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k + 1 - 1 - j)) * (u - v) :=
          (geom_sum₂_mul u v (k + 1)).symm
        have hin : ‖∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k + 1 - 1 - j)‖ ≤ r ^ k := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) ?_
          intro j hj
          have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖u‖ ^ j * ‖v‖ ^ (k + 1 - 1 - j) ≤ r ^ j * r ^ (k + 1 - 1 - j) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _)
                  (pow_le_pow_left₀ (norm_nonneg _) hv _)
                  (pow_nonneg (norm_nonneg _) _) (pow_nonneg hr _)
            _ = r ^ k := by rw [← pow_add]; congr 1; omega
        rw [hg, norm_mul, norm_mul, le_div_iff₀ hr0]
        have hc := hcoef (k + 1) (by omega)
        calc ‖T.coeff (k + 1)‖
              * (‖∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k + 1 - 1 - j)‖ * ‖u - v‖) * r
            ≤ ‖T.coeff (k + 1)‖ * (r ^ k * ‖u - v‖) * r :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hin (norm_nonneg _))
                  (norm_nonneg _)) hr
          _ = ‖T.coeff (k + 1)‖ * r ^ (k + 1) * ‖u - v‖ := by ring
          _ ≤ R * ‖u - v‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    calc ‖T.eval u - T.eval v‖ * r ≤ R * ‖u - v‖ / r * r := mul_le_mul_of_nonneg_right hb hr
      _ = R * ‖u - v‖ := div_mul_cancel₀ _ hrne
  have hfac : ∀ y : K, ∃ (lc : K) (s : Multiset K),
      (∀ β ∈ s, T.eval β = y) ∧ s ≠ 0 ∧
      (∀ t : K, ‖T.eval t - y‖ = ‖lc‖ * (s.map (fun β => ‖t - β‖)).prod) ∧
      (∀ i, 1 ≤ i → T.coeff i = lc * ((s.map (fun β => (X - C β : K[X]))).prod).coeff i) := by
    intro y
    obtain ⟨g, hg⟩ : ∃ g : K[X], g = T - C y := ⟨_, rfl⟩
    have hgd : g.natDegree = φ.natDegree := by rw [hg, Polynomial.natDegree_sub_C, hTd]
    have hg0 : g ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hgd
      omega
    have hcard : Multiset.card g.roots = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hprod : C g.leadingCoeff * ((g.roots.map (fun β => (X - C β : K[X]))).prod) = g :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    refine ⟨g.leadingCoeff, g.roots, ?_, ?_, ?_, ?_⟩
    · intro β hβ
      have h := (Polynomial.mem_roots hg0).1 hβ
      rw [Polynomial.IsRoot.def, hg, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at h
      exact h
    · intro h
      rw [h, Multiset.card_zero, hgd] at hcard
      omega
    · intro t
      have h1 : T.eval t - y = g.eval t := by rw [hg, Polynomial.eval_sub, Polynomial.eval_C]
      rw [h1]
      conv_lhs => rw [← hprod]
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hEv]
    · intro i hi
      have h1 : T.coeff i = g.coeff i := by
        rw [hg, Polynomial.coeff_sub, Polynomial.coeff_C_ne_zero (by omega), sub_zero]
      rw [h1]
      conv_lhs => rw [← hprod]
      rw [Polynomial.coeff_C_mul]
  have hsurj : ∀ y : K, ‖y - T.eval 0‖ ≤ R → ∃ u : K, ‖u‖ ≤ r ∧ T.eval u = y := by
    intro y hy
    by_contra hno
    push_neg at hno
    obtain ⟨lc, s, hroot, hs0, hev, hco⟩ := hfac y
    have hbig : ∀ β ∈ s, r < ‖β‖ := by
      intro β hβ
      by_contra hle
      exact hno β (not_lt.1 hle) (hroot β hβ)
    have hsne : s.toFinset.Nonempty := by
      obtain ⟨β, hβ⟩ := Multiset.exists_mem_of_ne_zero hs0
      exact ⟨β, Multiset.mem_toFinset.2 hβ⟩
    obtain ⟨β₀, hβ₀, hmin⟩ := Finset.exists_min_image s.toFinset (fun β : K => ‖β‖) hsne
    have hρ : r < ‖β₀‖ := hbig β₀ (Multiset.mem_toFinset.1 hβ₀)
    have h2 := F2 ‖β₀‖ (norm_nonneg _) s i0
    have hmaxeq : s.map (fun β => max ‖β₀‖ ‖β‖) = s.map (fun β => ‖β‖) :=
      Multiset.map_congr rfl (fun β hβ => max_eq_right (hmin β (Multiset.mem_toFinset.2 hβ)))
    rw [hmaxeq] at h2
    have h0 := hev 0
    have hneg : s.map (fun β => ‖(0 : K) - β‖) = s.map (fun β => ‖β‖) :=
      Multiset.map_congr rfl (fun β _ => by rw [zero_sub, norm_neg])
    rw [hneg] at h0
    have hc0 : T.coeff i0 ≠ 0 := by
      intro h
      rw [hR, h, norm_zero, zero_mul] at hRpos
      exact lt_irrefl _ hRpos
    have hlt : ‖T.coeff i0‖ * r ^ i0 < ‖T.coeff i0‖ * ‖β₀‖ ^ i0 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hρ hr (by omega)) (norm_pos_iff.2 hc0)
    have hle : ‖T.coeff i0‖ * ‖β₀‖ ^ i0 ≤ ‖y - T.eval 0‖ := by
      rw [hco i0 hi0, norm_mul, mul_assoc, norm_sub_rev, h0]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    rw [hR] at hy
    linarith
  have hb0 : T.eval 0 = φ.eval a := by rw [hTev, zero_add]
  have himg1 : ∀ x : K, x ∈ Metric.closedBall a r →
      φ.eval x ∈ Metric.closedBall (φ.eval a) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    have h := F1 (x - a) 0 hx (by rw [norm_zero]; exact hr)
    rw [hTev, hTev, sub_add_cancel, zero_add, sub_zero] at h
    have h' : ‖φ.eval x - φ.eval a‖ * r ≤ R * r := h.trans (mul_le_mul_of_nonneg_left hx hRpos.le)
    exact le_of_mul_le_mul_right h' hr0
  have hsurj' : ∀ y ∈ Metric.closedBall (φ.eval a) R,
      ∃ x ∈ Metric.closedBall a r, φ.eval x = y := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, ← hb0] at hy
    obtain ⟨u, hu, hTu⟩ := hsurj y hy
    refine ⟨u + a, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]; exact hu
    · rw [← hTev]; exact hTu
  refine ⟨φ.eval a, R, hRpos.le, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact himg1 x hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hsurj' y hy
      exact ⟨x, hx, hxy⟩
  · intro B hB
    have hne : ∀ b' : K, φ - C b' ≠ 0 := by
      intro b' h
      have h' := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_zero] at h'
      omega
    obtain ⟨A, hA⟩ : ∃ A : Finset K, ∀ x : K,
        x ∈ A ↔ (x ∈ Metric.closedBall a r ∧ ∃ b' ∈ B, φ.eval x = b') := by
      refine ⟨B.biUnion (fun b' => ((φ - C b').roots.toFinset).filter
        (fun x => x ∈ Metric.closedBall a r)), fun x => ⟨?_, ?_⟩⟩
      · intro hx
        obtain ⟨b', hb', hx'⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx'
        have hroot := (Polynomial.mem_roots (hne b')).1 (Multiset.mem_toFinset.1 hx1)
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hroot
        exact ⟨hx2, b', hb', hroot⟩
      · rintro ⟨hx2, b', hb', hroot⟩
        refine Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_filter.2
          ⟨Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hne b')).2 ?_), hx2⟩⟩
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
        exact hroot
    refine ⟨A, ?_, ?_, ?_⟩
    · intro x hx
      exact ((hA x).1 (Finset.mem_coe.1 hx)).1
    · intro _ hBne
      obtain ⟨b', hb'⟩ := hBne
      obtain ⟨x, hx, hxb⟩ := hsurj' b' (hB (Finset.mem_coe.2 hb'))
      exact ⟨x, (hA x).2 ⟨hx, b', hb', hxb⟩⟩
    · ext y
      simp only [Set.mem_image, Set.mem_diff, Set.mem_iUnion, Metric.mem_ball, exists_prop,
        not_exists, not_and, not_lt]
      constructor
      · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
        refine ⟨himg1 x hx, ?_⟩
        intro b' hb'
        by_contra hlt
        rw [not_le, dist_eq_norm] at hlt
        obtain ⟨lc, s, hroot, hs0, hev, hco⟩ := hfac b'
        have hxa : ‖x - a‖ ≤ r := by
          rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hx
        have hterm : ∀ β ∈ s, max r ‖β‖ ≤ ‖x - a - β‖ := by
          intro β hβ
          have hval : φ.eval (β + a) = b' := by rw [← hTev]; exact hroot β hβ
          rcases le_or_gt ‖β‖ r with hβr | hβr
          · rw [max_eq_left hβr]
            have hmem : β + a ∈ A := (hA _).2
              ⟨by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]; exact hβr,
                b', hb', hval⟩
            have h3 := hxA (β + a) hmem
            rw [dist_eq_norm] at h3
            have e : x - (β + a) = x - a - β := by ring
            rw [e] at h3
            exact h3
          · rw [max_eq_right hβr.le]
            have h1 := hsub (x - a) (x - a - β)
            have e : x - a - (x - a - β) = β := by ring
            rw [e] at h1
            rcases le_max_iff.1 h1 with h | h
            · exact absurd (h.trans hxa) (not_le.2 hβr)
            · exact h
        have hG := hmono s (fun β => max r ‖β‖) (fun β => ‖x - a - β‖)
          (fun β _ => le_max_of_le_left hr) hterm
        have h2 := F2 r hr s i0
        have hE := hev (x - a)
        rw [hTev, sub_add_cancel] at hE
        have hRle : R ≤ ‖φ.eval x - b'‖ := by
          rw [hR, hco i0 hi0, norm_mul, mul_assoc, hE]
          exact mul_le_mul_of_nonneg_left (h2.trans hG) (norm_nonneg _)
        linarith
      · rintro ⟨hy, hyB⟩
        obtain ⟨x, hx, hxy⟩ := hsurj' y hy
        refine ⟨x, ⟨hx, ?_⟩, hxy⟩
        intro a' ha'
        by_contra hlt
        rw [not_le, dist_eq_norm] at hlt
        obtain ⟨ha'ball, b', hb', hval⟩ := (hA a').1 ha'
        have hxa : ‖x - a‖ ≤ r := by
          rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hx
        have ha'a : ‖a' - a‖ ≤ r := by
          rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 ha'ball
        have h := F1 (x - a) (a' - a) hxa ha'a
        rw [hTev, hTev, sub_add_cancel, sub_add_cancel] at h
        have e : x - a - (a' - a) = x - a' := by ring
        rw [e, hxy, hval] at h
        have h3 : R * ‖x - a'‖ < R * r := mul_lt_mul_of_pos_left hlt hRpos
        have h4 : ‖y - b'‖ < R := lt_of_mul_lt_mul_right (h.trans_lt h3) hr
        have h5 := hyB b' hb'
        rw [dist_eq_norm] at h5
        linarith
