import OMAStatements.S_mo_39239_c2
import Mathlib

open Polynomial Filter

namespace FermatNS

open OMA.S_mo_39239_c2

theorem star_iff (n : ℕ) : Fermat NatStar n ↔ Fermat ℕ n := by
  constructor
  · intro h x y z hx hy hz e
    refine h (x : NatStar) (y : NatStar) (z : NatStar) ?_ ?_ ?_ ?_
    · exact_mod_cast hx
    · exact_mod_cast hy
    · exact_mod_cast hz
    · exact_mod_cast e
  · intro h x y z
    induction x using Filter.Germ.inductionOn with | _ x =>
    induction y using Filter.Germ.inductionOn with | _ y =>
    induction z using Filter.Germ.inductionOn with | _ z =>
    intro hx hy hz e
    have hx' : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), 1 ≤ x i := Filter.Germ.coe_le.1 hx
    have hy' : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), 1 ≤ y i := Filter.Germ.coe_le.1 hy
    have hz' : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), 1 ≤ z i := Filter.Germ.coe_le.1 hz
    have e' : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), x i ^ n + y i ^ n = z i ^ n :=
      Filter.Germ.coe_eq.1 e
    obtain ⟨i, h1, h2, h3, h4⟩ := (hx'.and (hy'.and (hz'.and e'))).exists
    exact h _ _ _ h1 h2 h3 h4

theorem nat_three_four (n : ℕ) (h : 3 ∣ n ∨ 4 ∣ n) : Fermat ℕ n := by
  have key : FermatLastTheoremFor n := by
    rcases h with h | h
    · exact FermatLastTheoremWith.mono h fermatLastTheoremThree
    · exact FermatLastTheoremWith.mono h fermatLastTheoremFour
  intro x y z hx hy hz
  exact key x y z (by omega) (by omega) (by omega)

theorem star_unbounded : ∃ ω : NatStar, ∀ k : ℕ, (k : NatStar) < ω := by
  refine ⟨((fun i : ℕ => i : ℕ → ℕ) : NatStar), fun k => ?_⟩
  have : ((fun _ : ℕ => k : ℕ → ℕ) : NatStar) < ((fun i : ℕ => i : ℕ → ℕ) : NatStar) := by
    refine Filter.Germ.coe_lt.2 ?_
    exact Nat.hyperfilter_le_atTop (eventually_gt_atTop k)
  exact this

/-- The infinite hyperreal at which polynomials are evaluated. -/
noncomputable abbrev HR : Type := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℝ

/-- Evaluation of a real polynomial along `0, 1, 2, ...`. -/
noncomputable def ev : ℝ[X] →+* HR :=
  (Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ)).comp
    (RingHom.pi fun i : ℕ => Polynomial.evalRingHom (i : ℝ))

theorem ev_apply (p : ℝ[X]) : ev p = ((fun i : ℕ => p.eval (i : ℝ) : ℕ → ℝ) : HR) := rfl

/-- Real polynomials with an integer constant term. -/
noncomputable def A : Subring ℝ[X] :=
  (Int.castRingHom ℝ).range.comap (Polynomial.constantCoeff)

theorem mem_A (p : ℝ[X]) : p ∈ A ↔ ∃ k : ℤ, (k : ℝ) = p.coeff 0 := by
  simp [A, Subring.mem_comap, RingHom.mem_range]

/-- Their values at the infinite point. -/
noncomputable def R : Subring HR := A.map ev

theorem ev_mem {p : ℝ[X]} (h : ∃ k : ℤ, (k : ℝ) = p.coeff 0) : ev p ∈ R :=
  ⟨p, (mem_A p).2 h, rfl⟩

theorem discrete (a : HR) (ha : a ∈ R) (h0 : 0 < a) : 1 ≤ a := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨k, hk⟩ := (mem_A p).1 hp
  rw [ev_apply] at h0 ⊢
  have h0' : ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 0 < p.eval (i : ℝ) := Filter.Germ.coe_lt.1 h0
  refine Filter.Germ.coe_le.2 ?_
  by_cases hd : p.degree ≤ 0
  · have hc := Polynomial.eq_C_of_degree_le_zero hd
    obtain ⟨i, hi⟩ := h0'.exists
    rw [hc, eval_C, ← hk] at hi
    have : (1 : ℤ) ≤ k := by exact_mod_cast hi
    refine Eventually.of_forall fun j => ?_
    change (1 : ℝ) ≤ p.eval (j : ℝ)
    rw [hc, eval_C, ← hk]
    exact_mod_cast this
  · push Not at hd
    rcases le_total 0 p.leadingCoeff with hl | hl
    · have ht := (p.tendsto_atTop_of_leadingCoeff_nonneg hd hl).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact Nat.hyperfilter_le_atTop (ht.eventually_ge_atTop 1)
    · have ht := (p.tendsto_atBot_of_leadingCoeff_nonpos hd hl).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have := Nat.hyperfilter_le_atTop (ht.eventually_le_atBot 0)
      obtain ⟨i, h1, h2⟩ := (h0'.and this).exists
      exact absurd h1 (not_lt.2 h2)

/-- The semiring of the non-negative values. -/
abbrev M : Type := {x : R // 0 ≤ x}

theorem M_div (m : ℕ) (hm : 1 ≤ m) (a : M) : ∃ q r : M, a = m * q + r ∧ r < m := by
  obtain ⟨⟨_, p, hp, rfl⟩, ha⟩ := a
  obtain ⟨k, hk⟩ := (mem_A p).1 hp
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hmR : (m : ℝ) ≠ 0 := by positivity
  -- the quotient polynomial
  let q : ℝ[X] := C ((m : ℝ)⁻¹) * (p - C ((k % m : ℤ) : ℝ))
  have hq : q ∈ A := by
    refine (mem_A _).2 ⟨k / m, ?_⟩
    have h := Int.mul_ediv_add_emod k m
    have h' : (m : ℝ) * ((k / m : ℤ) : ℝ) + ((k % m : ℤ) : ℝ) = k := by exact_mod_cast h
    simp only [q, coeff_C_mul, coeff_sub, coeff_C_zero, ← hk]
    field_simp
    linarith
  let r : ℕ := (k % m).toNat
  have hr : ((r : ℕ) : ℤ) = k % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne')
  have hrm : r < m := by
    have := Int.emod_lt_of_pos k hm'
    omega
  have hpq : p = (m : ℝ[X]) * q + (r : ℝ[X]) := by
    have e1 : ((k % m : ℤ) : ℝ) = (r : ℝ) := by rw [← hr]; simp
    have e2 : (m : ℝ[X]) = C (m : ℝ) := by simp
    have e3 : (r : ℝ[X]) = C (r : ℝ) := by simp
    simp only [q]
    rw [e1, e2, e3, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hmR]
    simp
  have hev : ev p = (m : HR) * ev q + (r : HR) := by
    conv_lhs => rw [hpq]
    simp
  have hp0 : (0 : HR) ≤ ev p := ha
  have hq0 : 0 ≤ ev q := by
    by_contra hneg
    push Not at hneg
    have h1 : 1 ≤ - ev q := discrete _ (R.neg_mem ⟨q, hq, rfl⟩) (by linarith)
    have h2 : (r : HR) < m := by exact_mod_cast hrm
    have h3 : (0 : HR) < m := lt_of_le_of_lt (by positivity) h2
    nlinarith
  refine ⟨⟨⟨ev q, q, hq, rfl⟩, hq0⟩, (r : M), ?_, ?_⟩
  swap
  · have h2 : (r : HR) < m := by exact_mod_cast hrm
    change (((r : M) : R) : HR) < (((m : M) : R) : HR)
    simpa using h2
  apply Subtype.ext
  apply Subtype.ext
  simpa using hev

theorem M_fermat (n : ℕ) (hn : 1 ≤ n) : ¬ Fermat M n := by
  intro h
  let c : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  have hc : c ^ n = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hc0 : 0 < c := by positivity
  have hpos : ∀ d : ℝ, 0 < d → 0 < ev (C d * X) := by
    intro d hd
    rw [ev_apply]
    refine Filter.Germ.coe_lt.2 ?_
    refine Nat.hyperfilter_le_atTop ((eventually_gt_atTop 0).mono fun i hi => ?_)
    have : (0 : ℝ) < i := by exact_mod_cast hi
    simpa using mul_pos hd this
  have hm : ∀ d : ℝ, ev (C d * X) ∈ R := fun d => ev_mem ⟨0, by simp⟩
  let e : ∀ d : ℝ, 0 < d → M := fun d hd => ⟨⟨_, hm d⟩, (hpos d hd).le⟩
  have h1 : ∀ d hd, 1 ≤ e d hd := fun d hd => discrete _ (hm d) (hpos d hd)
  refine h (e 1 one_pos) (e 1 one_pos) (e c hc0) (h1 1 one_pos) (h1 1 one_pos) (h1 c hc0) ?_
  apply Subtype.ext
  apply Subtype.ext
  change ev (C 1 * X) ^ n + ev (C 1 * X) ^ n = ev (C c * X) ^ n
  rw [← map_pow, ← map_pow, ← map_add]
  congr 1
  rw [mul_pow, mul_pow, ← C_pow, ← C_pow, hc, one_pow, ← add_mul, ← C_add]
  norm_num

end FermatNS

theorem OMA.solution : type_of% @OMA.S_mo_39239_c2.main := by
  refine ⟨FermatNS.star_iff, fun n _ h => (FermatNS.star_iff n).2 (FermatNS.nat_three_four n h),
    FermatNS.star_unbounded, FermatNS.M, inferInstance, inferInstance, inferInstance, ?_, ?_,
    FermatNS.M_div, FermatNS.M_fermat⟩
  · intro a b
    exact le_iff_exists_add
  · intro a ha
    exact FermatNS.discrete _ a.1.2 ha
