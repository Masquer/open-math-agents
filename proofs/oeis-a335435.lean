import OMAStatements.S_oeis_a335435
import Mathlib

/-!
OEIS A335435, assuming the Hardy-Littlewood prime tuples statement as given.

For an admissible set `h` every factor of the singular series is positive and differs from `1` by
at most `(card h / p)^2` once `p` exceeds the elements of `h`, so the product is not zero. Hence
the number of `n ≤ x` with all `n + d` prime is of exact order `x / (log x)^(card h)`, while adding
one more shift `e` gives a count of smaller order (the larger set is either admissible, of order
`x / (log x)^(card h + 1)`, or not admissible, and then the count is bounded). So infinitely many
`n` have all `n + d` prime and no `n + e` prime, for `e` in any finite set disjoint from `h`.

Take the shifts `M t^j`, `0 ≤ t ≤ k`, with `M = (k + 1)!`, and let `e` range over the other numbers
below `M k^j`. Then `n + M t^j`, `0 ≤ t ≤ k`, are consecutive primes; with `c` the number of primes
below `n` they are the primes of index `c + 1 + t`, and the points `(c + 1 + t, n + M t^j)` lie on
the polynomial `n + M (X - (c + 1))^j` of degree `j`. A polynomial of smaller degree through these
`k + 1 > j` points would be equal to it.
-/

namespace OMA.A335435

open OMA.S_oeis_a335435 Filter Asymptotics

/-- For an admissible set the residues modulo a prime miss a class. -/
lemma nu_lt (h : Finset ℕ) (hadm : Admissible h) (p : ℕ) (hp : p.Prime) : nu p h < p := by
  obtain ⟨r, hr⟩ := hadm p hp
  have hp0 : 0 < p := hp.pos
  have hsub : h.image (· % p) ⊆ (Finset.range p).erase ((p - r % p) % p) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 (Nat.mod_lt _ hp0)⟩
    intro heq
    apply hr d hd
    have h1 : d ≡ p - r % p [MOD p] := heq
    have h2 : r ≡ r % p [MOD p] := (Nat.mod_modEq r p).symm
    have h3 := h2.add h1
    have h4 : r % p + (p - r % p) = p := by
      have := Nat.mod_lt r hp0
      omega
    rw [h4] at h3
    exact (Nat.modEq_zero_iff_dvd).1 (h3.trans ((Nat.modEq_zero_iff_dvd).2 (dvd_refl p)))
  have h5 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (Nat.mod_lt _ hp0)), Finset.card_range] at h5
  unfold nu
  omega

/-- Bounds for one factor of the singular series, written with `u = 1 / p`. -/
lemma factor_bounds (m ν : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) (hνm : ν ≤ m)
    (hν : 0 < 1 - (ν : ℝ) * u) :
    0 < (1 - (ν : ℝ) * u) / (1 - u) ^ m ∧
    1 - ((m : ℝ) * u) ^ 2 ≤ (1 - (ν : ℝ) * u) / (1 - u) ^ m ∧
    (ν = m → (1 - (ν : ℝ) * u) / (1 - u) ^ m ≤ 1) := by
  have hD : 0 < (1 - u) ^ m := pow_pos (by linarith) _
  have hB1 : 1 + (m : ℝ) * u ≤ (1 + u) ^ m := one_add_mul_le_pow (by linarith) m
  have hB2 : (1 + u) ^ m * (1 - u) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hB3 : (1 + (m : ℝ) * u) * (1 - u) ^ m ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hB1 hD.le) hB2
  have hB4 : 0 < (1 + (m : ℝ) * u) * (1 - u) ^ m := mul_pos (by positivity) hD
  have hle : (ν : ℝ) * u ≤ (m : ℝ) * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hνm) hu0.le
  refine ⟨div_pos hν hD, ?_, ?_⟩
  · rw [le_div_iff₀ hD]
    have e : (1 - ((m : ℝ) * u) ^ 2) * (1 - u) ^ m
        = (1 - (m : ℝ) * u) * ((1 + (m : ℝ) * u) * (1 - u) ^ m) := by ring
    rw [e]
    by_cases hc : 0 ≤ 1 - (m : ℝ) * u
    · nlinarith [mul_le_mul_of_nonneg_left hB3 hc]
    · nlinarith [mul_pos (neg_pos.2 (lt_of_not_ge hc)) hB4]
  · intro hνeq
    rw [div_le_one hD, hνeq]
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) m
    have e : (1 : ℝ) + -u = 1 - u := by ring
    rw [e] at h1
    linarith

/-- The singular series of an admissible set is not zero. -/
lemma singSeries_ne_zero (h : Finset ℕ) (hadm : Admissible h) : singSeries h ≠ 0 := by
  obtain ⟨F, hF⟩ : ∃ F : Nat.Primes → ℝ, ∀ p, F p =
      (1 - (nu (p : ℕ) h : ℝ) / ((p : ℕ) : ℝ)) / (1 - 1 / ((p : ℕ) : ℝ)) ^ h.card :=
    ⟨_, fun _ => rfl⟩
  have hfacts : ∀ p : Nat.Primes, 0 < F p ∧ 1 - (h.card : ℝ) ^ 2 * (1 / ((p : ℕ) : ℝ) ^ 2) ≤ F p ∧
      ((∀ d ∈ h, d < (p : ℕ)) → F p ≤ 1) := by
    intro p
    have hp : (p : ℕ).Prime := p.2
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hnu : nu (p : ℕ) h < (p : ℕ) := nu_lt h hadm p hp
    have hnum : nu (p : ℕ) h ≤ h.card := Finset.card_image_le
    have hu0 : (0 : ℝ) < 1 / ((p : ℕ) : ℝ) := by positivity
    have hu1 : 1 / ((p : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp0 (by norm_num)]
      linarith
    have hν : 0 < 1 - (nu (p : ℕ) h : ℝ) * (1 / ((p : ℕ) : ℝ)) := by
      have h1 : (nu (p : ℕ) h : ℝ) + 1 ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hnu
      have h2 : (nu (p : ℕ) h : ℝ) * (1 / ((p : ℕ) : ℝ)) ≤ (((p : ℕ) : ℝ) - 1) * (1 / ((p : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hu0.le
      have h3 : (((p : ℕ) : ℝ) - 1) * (1 / ((p : ℕ) : ℝ)) = 1 - 1 / ((p : ℕ) : ℝ) := by
        field_simp
      linarith
    have hb := factor_bounds h.card (nu (p : ℕ) h) (1 / ((p : ℕ) : ℝ)) hu0 hu1 hnum hν
    have e1 : (nu (p : ℕ) h : ℝ) * (1 / ((p : ℕ) : ℝ)) = (nu (p : ℕ) h : ℝ) / ((p : ℕ) : ℝ) := by
      ring
    have e2 : ((h.card : ℝ) * (1 / ((p : ℕ) : ℝ))) ^ 2
        = (h.card : ℝ) ^ 2 * (1 / ((p : ℕ) : ℝ) ^ 2) := by
      ring
    rw [e1, e2, ← hF p] at hb
    refine ⟨hb.1, hb.2.1, fun hlt => hb.2.2 ?_⟩
    unfold nu
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb' hab
    have hab' : a % (p : ℕ) = b % (p : ℕ) := hab
    rwa [Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb')] at hab'
  have hS : singSeries h = ∏' p : Nat.Primes, (1 + (F p - 1)) := by
    unfold singSeries
    refine tprod_congr fun p => ?_
    rw [hF p]
    ring
  rw [hS]
  refine tprod_one_add_ne_zero_of_summable (fun p => ?_) ?_
  · have := (hfacts p).1
    linarith
  · have hs : Summable (fun p : Nat.Primes => (h.card : ℝ) ^ 2 * (1 / ((p : ℕ) : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
        Nat.Primes.coe_nat_injective).mul_left _
    refine Summable.of_norm_bounded_eventually hs ?_
    rw [Filter.eventually_cofinite]
    refine Set.Finite.subset ((Set.finite_Iic (h.sup id)).preimage
      (Nat.Primes.coe_nat_injective.injOn)) ?_
    intro p hp
    by_contra hcon
    apply hp
    have hlt : ∀ d ∈ h, d < (p : ℕ) := by
      intro d hd
      have h1 : d ≤ h.sup id := Finset.le_sup (f := id) hd
      have h2 : ¬ ((p : ℕ) ≤ h.sup id) := hcon
      omega
    obtain ⟨-, hlow, hup⟩ := hfacts p
    have hup' := hup hlt
    rw [norm_norm, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- Infinitely many `n` have all `n + d`, `d ∈ h`, prime and no `n + e`, `e ∈ E`, prime. -/
lemma infinite_pattern (hPT : PrimeTuplesConjecture) (h : Finset ℕ) (hne : h.Nonempty)
    (hadm : Admissible h) (E : Finset ℕ) (hE : ∀ e ∈ E, e ∉ h) :
    Set.Infinite {n : ℕ | (∀ d ∈ h, (n + d).Prime) ∧ ∀ e ∈ E, ¬ (n + e).Prime} := by
  intro hfin
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = h.card := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → ℝ, ∀ i x, G i x = (x : ℝ) / Real.log (x : ℝ) ^ i :=
    ⟨fun i x => (x : ℝ) / Real.log (x : ℝ) ^ i, fun _ _ => rfl⟩
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogpos : ∀ᶠ x : ℕ in atTop, 0 < Real.log (x : ℝ) := hlog.eventually_gt_atTop 0
  -- one more power of the logarithm makes the comparison function smaller
  have hstep : (G (m + 1)) =o[atTop] (G m) := by
    have h0 : (fun x : ℕ => (Real.log (x : ℝ))⁻¹) =o[atTop] (fun _ : ℕ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 hlog.inv_tendsto_atTop
    refine ((isBigO_refl (G m) atTop).mul_isLittleO h0).congr (fun x => ?_) (fun x => mul_one _)
    rw [hG, hG, ← div_eq_mul_inv, div_div, ← pow_succ]
  -- constants are of smaller order
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (G m) := by
    have h0 : (fun x : ℕ => Real.log (x : ℝ) ^ m) =o[atTop] (fun x : ℕ => (x : ℝ)) :=
      (Real.isLittleO_pow_log_id_atTop (n := m)).comp_tendsto tendsto_natCast_atTop_atTop
    have h1 := h0.mul_isBigO (isBigO_refl (fun x : ℕ => (Real.log (x : ℝ) ^ m)⁻¹) atTop)
    refine h1.congr' ?_ (Eventually.of_forall fun x => ?_)
    · filter_upwards [hlogpos] with x hx
      exact mul_inv_cancel₀ (pow_pos hx m).ne'
    · rw [hG, div_eq_mul_inv]
  -- with one more shift the count is of smaller order
  have hsmall : ∀ e ∈ E, (fun x => (count (insert e h) x : ℝ)) =o[atTop] (G m) := by
    intro e he
    have heh : e ∉ h := hE e he
    by_cases hA : Admissible (insert e h)
    · have h5 := (hPT _ (Finset.insert_nonempty e h) hA).isBigO
      have hc : (insert e h).card = m + 1 := by rw [Finset.card_insert_of_notMem heh, hm]
      have h6 : (fun x : ℕ =>
          singSeries (insert e h) * (x : ℝ) / Real.log (x : ℝ) ^ (insert e h).card)
          =O[atTop] (G (m + 1)) := by
        refine (isBigO_const_mul_self (singSeries (insert e h)) (G (m + 1)) atTop).congr_left
          fun x => ?_
        rw [hG, hc, mul_div_assoc]
      exact (h5.trans h6).trans_isLittleO hstep
    · obtain ⟨q, hq, hr⟩ : ∃ q : ℕ, q.Prime ∧ ∀ r : ℕ, ∃ d ∈ insert e h, q ∣ r + d := by
        by_contra hcon
        apply hA
        intro p hp
        by_contra hno
        refine hcon ⟨p, hp, fun r => ?_⟩
        by_contra hr
        exact hno ⟨r, fun d hd hdvd => hr ⟨d, hd, hdvd⟩⟩
      have hle : ∀ x, count (insert e h) x ≤ q + 1 := by
        intro x
        unfold count
        refine le_trans (Finset.card_le_card (t := Finset.range (q + 1)) fun n hn => ?_)
          (Finset.card_range _).le
        obtain ⟨d, hd, hdvd⟩ := hr n
        have h7 := (Nat.prime_dvd_prime_iff_eq hq ((Finset.mem_filter.1 hn).2 d hd)).1 hdvd
        exact Finset.mem_range.2 (by omega)
      have h6 : (fun x => (count (insert e h) x : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
        IsBigO.of_bound ((q : ℝ) + 1) (Eventually.of_forall fun x => by
          rw [Real.norm_natCast, norm_one, mul_one]
          exact_mod_cast hle x)
      exact h6.trans_isLittleO hone
  -- every `n` counted for `h` is one of the finitely many good ones or is counted for a larger set
  have hle : ∀ x, (count h x : ℝ) ≤
      (hfin.toFinset.card : ℝ) + ∑ e ∈ E, (count (insert e h) x : ℝ) := by
    intro x
    have hnat : count h x ≤ hfin.toFinset.card + ∑ e ∈ E, count (insert e h) x := by
      unfold count
      have hsub : (Finset.range (x + 1)).filter (fun n => ∀ d ∈ h, (n + d).Prime) ⊆
          hfin.toFinset ∪ E.biUnion (fun e =>
            (Finset.range (x + 1)).filter (fun n => ∀ d ∈ insert e h, (n + d).Prime)) := by
        intro n hn
        obtain ⟨hnr, hnp⟩ := Finset.mem_filter.1 hn
        by_cases hgood : ∀ e ∈ E, ¬ (n + e).Prime
        · exact Finset.mem_union_left _ (hfin.mem_toFinset.2 ⟨hnp, hgood⟩)
        · obtain ⟨e, he, hep⟩ : ∃ e ∈ E, (n + e).Prime := by
            by_contra hcon
            exact hgood fun e he hp => hcon ⟨e, he, hp⟩
          refine Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨hnr, ?_⟩⟩)
          intro d hd
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact hep
          · exact hnp d hd
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hnat
  have hsum : (fun x : ℕ => (hfin.toFinset.card : ℝ) + ∑ e ∈ E, (count (insert e h) x : ℝ))
      =o[atTop] (G m) :=
    ((isBigO_const_const _ one_ne_zero atTop).trans_isLittleO hone).add (IsLittleO.fun_sum hsmall)
  have hcount : (fun x => (count h x : ℝ)) =o[atTop] (G m) := by
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans_isLittleO hsum
    rw [Real.norm_natCast, one_mul, Real.norm_eq_abs]
    exact le_trans (hle x) (le_abs_self _)
  -- but the count for `h` is of the exact order `G m`
  have hS := singSeries_ne_zero h hadm
  have hGO : (G m) =O[atTop] (fun x => (count h x : ℝ)) := by
    refine ((isBigO_self_const_mul hS (G m) atTop).congr_right fun x => ?_).trans
      (hPT h hne hadm).isBigO_symm
    rw [hG, hm, mul_div_assoc]
  have hfreq : ∃ᶠ x : ℕ in atTop, G m x ≠ 0 := by
    refine Eventually.frequently ?_
    filter_upwards [hlogpos, eventually_gt_atTop 0] with x hx hx0
    rw [hG]
    exact (div_pos (by exact_mod_cast hx0) (pow_pos hx m)).ne'
  exact isLittleO_irrefl hfreq (hGO.trans_isLittleO hcount)

/-- From a prime to the next one the number of smaller primes goes up by one. -/
lemma count_next {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, (∀ m, p < m → m < p + 1 + d → ¬ m.Prime) →
      Nat.count Nat.Prime (p + 1 + d) = Nat.count Nat.Prime p + 1 := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [add_zero, Nat.count_succ, if_pos hp]
  | succ d ih =>
    intro h
    have h1 := ih (fun m hm1 hm2 => h m hm1 (by omega))
    have h2 : ¬ (p + 1 + d).Prime := h _ (by omega) (by omega)
    rw [← add_assoc, Nat.count_succ, if_neg h2, h1]

/-- A set occupying fewer than `p` classes modulo every prime `p` is admissible. -/
lemma admissible_of_card (h : Finset ℕ) (hc : ∀ p : ℕ, p.Prime → (h.image (· % p)).card < p) :
    Admissible h := by
  intro p hp
  have h1 : (h.image (· % p)).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact hc p hp
  obtain ⟨c, hcr, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  have hcp : c < p := Finset.mem_range.1 hcr
  refine ⟨p - c, fun d hd hdvd => hcn (Finset.mem_image.2 ⟨d, hd, ?_⟩)⟩
  obtain ⟨q, hq⟩ := hdvd
  have h2 : d + p = c + p * q := by omega
  have h3 : (d + p) % p = (c + p * q) % p := by rw [h2]
  rwa [Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcp] at h3

end OMA.A335435

open OMA.S_oeis_a335435 OMA.A335435 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335435.main := by
  intro hPT k hk j hj1 hjk
  have hj0 : j ≠ 0 := by omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (k + 1).factorial := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact Nat.factorial_pos _
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ t, g t = M * t ^ j := ⟨fun t => M * t ^ j, fun _ => rfl⟩
  have hgmono : StrictMono g := by
    intro a b hab
    rw [hg, hg]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hab hj0) hM0
  have hg0 : g 0 = 0 := by rw [hg, zero_pow hj0, mul_zero]
  obtain ⟨h, hh⟩ : ∃ h : Finset ℕ, h = (Finset.range (k + 1)).image g := ⟨_, rfl⟩
  have hmem : ∀ t, t ≤ k → g t ∈ h := by
    intro t ht
    rw [hh]
    exact Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), rfl⟩
  have hne : h.Nonempty := ⟨g 0, hmem 0 (Nat.zero_le k)⟩
  have hadm : Admissible h := by
    refine admissible_of_card h fun p hp => ?_
    by_cases hpk : p ≤ k + 1
    · have hpM : p ∣ M := by
        rw [hM]
        exact (Nat.Prime.dvd_factorial hp).2 hpk
      have hsub : h.image (· % p) ⊆ {0} := by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
        rw [hh] at hd
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hd
        rw [Finset.mem_singleton, hg]
        exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hpM _)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at h1
      have h2 := hp.two_le
      omega
    · have h1 : (h.image (· % p)).card ≤ h.card := Finset.card_image_le
      have h2 : h.card ≤ k + 1 := by
        rw [hh]
        exact le_trans Finset.card_image_le (Finset.card_range _).le
      omega
  obtain ⟨E, hE⟩ : ∃ E : Finset ℕ, E = (Finset.range (g k)).filter (fun e => e ∉ h) := ⟨_, rfl⟩
  have hEh : ∀ e ∈ E, e ∉ h := by
    intro e he
    rw [hE] at he
    exact (Finset.mem_filter.1 he).2
  have hinf := infinite_pattern hPT h hne hadm E hEh
  have hprime0 : ∀ a : ℕ, (∀ d ∈ h, (a + d).Prime) → a.Prime := by
    intro a ha
    have h1 := ha (g 0) (hmem 0 (Nat.zero_le k))
    rwa [hg0, add_zero] at h1
  refine (hinf.image (f := fun n => Nat.count Nat.Prime n + 1 + k) ?_).mono ?_
  · intro a ha b hb hab
    have hab' : Nat.count Nat.Prime a + 1 + k = Nat.count Nat.Prime b + 1 + k := hab
    exact Nat.count_injective (hprime0 a ha.1) (hprime0 b hb.1) (by omega)
  · rintro _ ⟨n, ⟨hpr, hnp⟩, rfl⟩
    show k < Nat.count Nat.Prime n + 1 + k ∧
      T (Nat.count Nat.Prime n + 1 + k) (Nat.count Nat.Prime n + 1 + k - k) = j
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = Nat.count Nat.Prime n := ⟨_, rfl⟩
    rw [← hc]
    -- the shifted points are consecutive primes
    have hcount : ∀ t, t ≤ k → Nat.count Nat.Prime (n + g t) = c + t := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [hg0, add_zero, add_zero, hc]
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have hlt : g t < g (t + 1) := hgmono (Nat.lt_succ_self t)
        have hgap : ∀ m, n + g t < m → m < n + g t + 1 + (g (t + 1) - g t - 1) → ¬ m.Prime := by
          intro m hm1 hm2
          have he : m - n ∈ E := by
            rw [hE, Finset.mem_filter, Finset.mem_range]
            refine ⟨?_, ?_⟩
            · have h3 : g (t + 1) ≤ g k := hgmono.monotone ht
              omega
            · intro hin
              rw [hh] at hin
              obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hin
              have h3 : g t < g s := by omega
              have h4 : g s < g (t + 1) := by omega
              have h5 : t < s := hgmono.lt_iff_lt.1 h3
              have h6 : s < t + 1 := hgmono.lt_iff_lt.1 h4
              omega
          have h7 := hnp (m - n) he
          rwa [show n + (m - n) = m by omega] at h7
        have h2 := count_next (hpr (g t) (hmem t (by omega))) (g (t + 1) - g t - 1) hgap
        rw [show n + g t + 1 + (g (t + 1) - g t - 1) = n + g (t + 1) by omega] at h2
        rw [h2, h1]
        omega
    have hnth : ∀ t, t ≤ k → OMA.S_oeis_a335435.prime (c + 1 + t) = n + g t := by
      intro t ht
      unfold OMA.S_oeis_a335435.prime
      rw [show c + 1 + t - 1 = Nat.count Nat.Prime (n + g t) by rw [hcount t ht]; omega]
      exact Nat.nth_count (hpr (g t) (hmem t ht))
    refine ⟨by omega, ?_⟩
    rw [show c + 1 + k - k = c + 1 by omega]
    -- the interpolating polynomial
    obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℚ, Q = Polynomial.C (n : ℚ) +
        Polynomial.C (M : ℚ) * (Polynomial.X - Polynomial.C ((c : ℚ) + 1)) ^ j := ⟨_, rfl⟩
    have hQeval : ∀ t, t ≤ k → Q.eval ((c + 1 + t : ℕ) : ℚ) = ((n + g t : ℕ) : ℚ) := by
      intro t _
      rw [hQ, hg]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      push_cast
      ring
    have hQdeg : Q.natDegree ≤ j := by
      rw [hQ]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]
        exact Nat.zero_le _
      · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        refine le_trans Polynomial.natDegree_pow_le ?_
        rw [Polynomial.natDegree_X_sub_C, mul_one]
    have hQcoeff : Q.coeff j = (M : ℚ) := by
      have hmon := ((Polynomial.monic_X_sub_C ((c : ℚ) + 1)).pow j).coeff_natDegree
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hmon
      rw [hQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, hmon, Polynomial.coeff_C, if_neg hj0,
        zero_add, mul_one]
    have hinterp : ∀ i ∈ Finset.Icc (c + 1) (c + 1 + k),
        Q.eval (i : ℚ) = (OMA.S_oeis_a335435.prime i : ℚ) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
      obtain ⟨t, rfl⟩ : ∃ t, i = c + 1 + t := ⟨i - (c + 1), by omega⟩
      rw [hnth t (by omega), hQeval t (by omega)]
    unfold T
    apply le_antisymm
    · exact Nat.sInf_le ⟨Q, hQdeg, hinterp⟩
    · refine le_csInf ⟨j, Q, hQdeg, hinterp⟩ ?_
      rintro d ⟨P, hPd, hPi⟩
      by_contra hlt
      have hdj : d < j := Nat.lt_of_not_le hlt
      have hzero : P - Q = 0 := by
        refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q)
          ((Finset.Icc (c + 1) (c + 1 + k)).image (fun i : ℕ => (i : ℚ))) ?_ ?_
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
          rw [Polynomial.eval_sub, hPi i hi, hinterp i hi, sub_self]
        · rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
          have h1 := Polynomial.natDegree_sub_le P Q
          have h2 : max P.natDegree Q.natDegree ≤ j := max_le (by omega) hQdeg
          omega
      have hPQ : P = Q := sub_eq_zero.1 hzero
      have h3 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hPQ, hQcoeff] at h3
      have h4 : (M : ℚ) ≠ 0 := by exact_mod_cast hM0.ne'
      exact h4 h3
