import OMAStatements.S_mo_82809
import Mathlib

namespace OMA.MO82809

open OMA.S_mo_82809

open OMA.S_mo_82809

open Complex
open scoped ComplexConjugate

theorem c2 : conj (2 : ℂ) = 2 := by exact_mod_cast Complex.conj_ofReal 2

theorem c4 : conj (4 : ℂ) = 4 := by exact_mod_cast Complex.conj_ofReal 4

theorem c60 : conj (60 : ℂ) = 60 := by exact_mod_cast Complex.conj_ofReal 60

theorem c140 : conj (140 : ℂ) = 140 := by exact_mod_cast Complex.conj_ofReal 140

noncomputable def cj (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) :
    L.lattice ≃ L.lattice where
  toFun l := ⟨conj (l : ℂ), h _ l.2⟩
  invFun l := ⟨conj (l : ℂ), h _ l.2⟩
  left_inv _ := Subtype.ext (Complex.conj_conj _)
  right_inv _ := Subtype.ext (Complex.conj_conj _)

theorem G_real (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (n : ℕ) :
    conj (L.G n) = L.G n := by
  unfold PeriodPair.G
  rw [Complex.conj_tsum]
  rw [← (cj L h).tsum_eq (fun l : L.lattice => ((l : ℂ) ^ n)⁻¹)]
  apply tsum_congr
  intro l
  simp [cj]

theorem P_real (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) :
    conj (L.weierstrassP 1) = L.weierstrassP 1 := by
  unfold PeriodPair.weierstrassP
  rw [Complex.conj_tsum]
  rw [← (cj L h).tsum_eq (fun l : L.lattice => (1 / ((1 : ℂ) - l) ^ 2 - 1 / (l : ℂ) ^ 2))]
  apply tsum_congr
  intro l
  simp [cj]

theorem Q_real (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) :
    conj (L.derivWeierstrassP 1) = L.derivWeierstrassP 1 := by
  unfold PeriodPair.derivWeierstrassP
  rw [map_neg, Complex.conj_tsum]
  rw [← (cj L h).tsum_eq (fun l : L.lattice => (2 / ((1 : ℂ) - l) ^ 3))]
  congr 1
  apply tsum_congr
  intro l
  simp [cj, c2]

theorem disc (L : PeriodPair) (u : ℂ) :
    (curve L u).Δ = u ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem elliptic_iff (L : PeriodPair) (u : ℂ) :
    (curve L u).IsElliptic ↔ u ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ≠ 0 := by
  rw [← disc]
  constructor
  · intro h
    exact h.isUnit.ne_zero
  · intro h
    exact ⟨isUnit_iff_ne_zero.mpr h⟩

theorem eqn (L : PeriodPair) (h1 : (1 : ℂ) ∉ L.lattice) (u : ℂ) :
    (curve L u).toAffine.Equation (markX L u) (markY L u) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := L.derivWeierstrassP_sq 1 h1
  simp only [curve, markX, markY]
  linear_combination (u ^ 6 / 4) * h

theorem descend (F : Subfield ℂ) {f ρ c : ℂ} (k : ℕ) (hf : f ∈ F) (hf0 : f ≠ 0)
    (hρ : conj ρ = ρ) (hc : conj c = c) (h : (f * ρ) ^ k * c ∈ F) :
    ρ ^ k * c ∈ F ⊓ Complex.ofRealHom.fieldRange := by
  rw [Subfield.mem_inf]
  constructor
  · have h2 : (f ^ k)⁻¹ * ((f * ρ) ^ k * c) = ρ ^ k * c := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hf0), one_mul]
    rw [← h2]
    exact F.mul_mem (F.inv_mem (F.pow_mem hf k)) h
  · have h3 : conj (ρ ^ k * c) = ρ ^ k * c := by simp [hρ, hc]
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h3
    exact RingHom.mem_fieldRange.mpr ⟨r, hr.symm⟩

theorem main' :
    ∀ (L : PeriodPair) (F : Subfield ℂ),
      (1 : ℂ) ∉ L.lattice →
      (∀ z ∈ L.lattice, conj z ∈ L.lattice) →
      (∀ u : ℂ, u ≠ 0 → curve L u = curve L 1 → markX L u = markX L 1 →
        markY L u = markY L 1 → u = 1) →
      HasMarkedModel L F → HasMarkedModel L (F ⊓ Complex.ofRealHom.fieldRange) := by
  intro L F h1 hconj hrig hmod
  obtain ⟨u, hu, hell, -, ha4, ha6, hX, hY⟩ := hmod
  have hg2 : conj L.g₂ = L.g₂ := by
    unfold PeriodPair.g₂
    rw [map_mul, G_real L hconj, c60]
  have hg3 : conj L.g₃ = L.g₃ := by
    unfold PeriodPair.g₃
    rw [map_mul, G_real L hconj, c140]
  have hP := P_real L hconj
  have hQ := Q_real L hconj
  have hQ0 : L.derivWeierstrassP 1 ≠ 0 := by
    intro h0
    have h2 := hrig (-1) (by norm_num) (by norm_num [curve]) (by norm_num [markX])
      (by norm_num [markY, h0])
    norm_num at h2
  have ha4' : u ^ 4 * (-L.g₂ / 4) ∈ F := ha4
  have ha6' : u ^ 6 * (-L.g₃ / 4) ∈ F := ha6
  have hX' : u ^ 2 * L.weierstrassP 1 ∈ F := hX
  have hY' : u ^ 3 * (L.derivWeierstrassP 1 / 2) ∈ F := hY
  have key : ∃ f ρ : ℂ, f ∈ F ∧ f ≠ 0 ∧ conj ρ = ρ ∧ ρ ≠ 0 ∧ u = f * ρ := by
    by_cases hP0 : L.weierstrassP 1 = 0
    · have hg0 : L.g₂ ≠ 0 := by
        intro h0
        obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 :=
          ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
        have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
        have e6 : ζ ^ 6 = 1 := by
          rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h3, one_pow]
        have h4 := hrig ζ (hζ.ne_zero (by norm_num))
          (by unfold curve; rw [h0, e6]; simp)
          (by simp [markX, hP0])
          (by unfold markY; rw [h3, one_pow])
        exact hζ.ne_one (by norm_num) h4
      refine ⟨u ^ 4 * (-L.g₂ / 4) / (u ^ 3 * (L.derivWeierstrassP 1 / 2)),
        L.derivWeierstrassP 1 / 2 / (-L.g₂ / 4), F.div_mem ha4' hY', ?_, ?_, ?_, ?_⟩
      · exact div_ne_zero (mul_ne_zero (pow_ne_zero 4 hu)
          (div_ne_zero (neg_ne_zero.mpr hg0) (by norm_num)))
          (mul_ne_zero (pow_ne_zero 3 hu) (div_ne_zero hQ0 (by norm_num)))
      · simp [hQ, hg2, c2, c4]
      · exact div_ne_zero (div_ne_zero hQ0 (by norm_num))
          (div_ne_zero (neg_ne_zero.mpr hg0) (by norm_num))
      · field_simp
    · refine ⟨u ^ 3 * (L.derivWeierstrassP 1 / 2) / (u ^ 2 * L.weierstrassP 1),
        L.weierstrassP 1 / (L.derivWeierstrassP 1 / 2), F.div_mem hY' hX', ?_, ?_, ?_, ?_⟩
      · exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 hu) (div_ne_zero hQ0 (by norm_num)))
          (mul_ne_zero (pow_ne_zero 2 hu) hP0)
      · simp [hQ, hP, c2]
      · exact div_ne_zero hP0 (div_ne_zero hQ0 (by norm_num))
      · field_simp
  obtain ⟨f, ρ, hf, hf0, hρ, hρ0, rfl⟩ := key
  have hD : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 :=
    right_ne_zero_of_mul ((elliptic_iff L (f * ρ)).mp hell)
  unfold HasMarkedModel
  refine ⟨ρ, hρ0, (elliptic_iff L ρ).mpr (mul_ne_zero (pow_ne_zero 12 hρ0) hD), eqn L h1 ρ,
    ?_, ?_, ?_, ?_⟩
  · exact descend F 4 hf hf0 hρ (by simp [hg2, c4]) ha4'
  · exact descend F 6 hf hf0 hρ (by simp [hg3, c4]) ha6'
  · exact descend F 2 hf hf0 hρ hP hX'
  · exact descend F 3 hf hf0 hρ (by simp [hQ, c2]) hY'

end OMA.MO82809

theorem OMA.solution : type_of% @OMA.S_mo_82809.main := by
  exact OMA.MO82809.main'
