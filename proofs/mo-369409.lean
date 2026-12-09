import OMAStatements.S_mo_369409
import Mathlib

namespace OMA.MO369409

theorem key (A : Type) [CStarAlgebra A] (p q x0 y0 : A) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hxy : x0 * y0 = q) (hyx : y0 * x0 = p) :
    ∃ v : A, star v * v = p ∧ v * star v = q := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hpp : p * p = p := hp.isIdempotentElem
  have hqq : q * q = q := hq.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  have hqs : star q = q := hq.isSelfAdjoint
  obtain ⟨x, hx⟩ : ∃ x : A, x = x0 * p := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : A, y = p * y0 := ⟨_, rfl⟩
  have hxp : x * p = x := by rw [hx, mul_assoc, hpp]
  have hpy : p * y = y := by rw [hy, ← mul_assoc, hpp]
  have hxy' : x * y = q := by
    calc x * y = x0 * (p * p) * y0 := by rw [hx, hy]; simp only [mul_assoc]
      _ = x0 * (y0 * x0) * y0 := by rw [hpp, hyx]
      _ = (x0 * y0) * (x0 * y0) := by simp only [mul_assoc]
      _ = q := by rw [hxy, hqq]
  have hyx' : y * x = p := by
    calc y * x = p * (y0 * x0) * p := by rw [hx, hy]; simp only [mul_assoc]
      _ = p := by rw [hyx, hpp, hpp]
  have hqx : q * x = x := by rw [← hxy', mul_assoc, hyx', hxp]
  have hyq : y * q = y := by rw [← hxy', ← mul_assoc, hyx', hpy]
  have hsxq : star x * q = star x := by
    have h := congrArg star hqx
    rwa [star_mul, hqs] at h
  have hpsx : p * star x = star x := by
    have h := congrArg star hxp
    rwa [star_mul, hps] at h
  have hsyp : star y * p = star y := by
    have h := congrArg star hpy
    rwa [star_mul, hps] at h
  have h1p : (0 : A) ≤ 1 - p := by
    have h := star_mul_self_nonneg (1 - p)
    rwa [star_sub, star_one, hps, mul_sub, mul_one, sub_mul, one_mul, hpp, sub_self, sub_zero] at h
  obtain ⟨c, hc⟩ : ∃ c : A, c = y * star y + (1 - p) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact add_nonneg (mul_star_self_nonneg y) h1p
  have hsp : star x * x * p = star x * x := by rw [mul_assoc, hxp]
  have hsyy : star x * x * (y * star y) = p := by
    calc star x * x * (y * star y) = star x * (x * y) * star y := by simp only [mul_assoc]
      _ = star (y * x) := by rw [hxy', hsxq, star_mul]
      _ = p := by rw [hyx', hps]
  have hsc : star x * x * c = p := by
    rw [hc, mul_add, hsyy, mul_sub, mul_one, hsp, sub_self, add_zero]
  have hcp : c * p = y * star y := by
    rw [hc, add_mul, mul_assoc, hsyp, sub_mul, one_mul, hpp, sub_self, add_zero]
  have hpc : p * c = y * star y := by
    rw [hc, mul_add, ← mul_assoc, hpy, mul_sub, mul_one, hpp, sub_self, add_zero]
  have hcs : c * (star x * x) = p := by
    have e1 : y * star y * (star x * x) = p := by
      calc y * star y * (star x * x) = y * star (x * y) * x := by
            rw [star_mul]; simp only [mul_assoc]
        _ = p := by rw [hxy', hqs, hyq, hyx']
    have e2 : p * (star x * x) = star x * x := by rw [← mul_assoc, hpsx]
    rw [hc, add_mul, sub_mul, one_mul, e1, e2, sub_self, add_zero]
  have hcb : c * (star x * x + (1 - p)) = 1 := by
    rw [mul_add, hcs, mul_sub, mul_one, hcp, hc]
    abel
  obtain ⟨a, ha⟩ : ∃ a : A, a = CFC.sqrt c := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact CFC.sqrt_nonneg c
  have haa : a * a = c := by
    rw [ha]
    exact CFC.sqrt_mul_sqrt_self c hc0
  have has : star a = a := IsSelfAdjoint.of_nonneg ha0
  obtain ⟨u, hu⟩ : ∃ u : A, u = 1 - (p + p) := ⟨_, rfl⟩
  have hus : star u = u := by rw [hu, star_sub, star_one, star_add, hps]
  have huu : u * u = 1 := by
    rw [hu]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, hpp]
    abel
  have huc : u * c = c * u := by
    rw [hu, sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add, hpc, hcp]
  have hconj0 : 0 ≤ u * a * u := by
    have h := star_left_conjugate_nonneg ha0 u
    rwa [hus] at h
  have hconjsq : u * a * u * (u * a * u) = c := by
    calc u * a * u * (u * a * u) = u * a * (u * u) * a * u := by simp only [mul_assoc]
      _ = u * (a * a) * u := by rw [huu, mul_one]; simp only [mul_assoc]
      _ = c * (u * u) := by rw [haa, huc, mul_assoc]
      _ = c := by rw [huu, mul_one]
  have hfix : a = u * a * u := by
    rw [ha]
    exact CFC.sqrt_unique (by rw [← ha]; exact hconjsq) (by rw [← ha]; exact hconj0)
  have hua : u * a = a * u := by
    calc u * a = u * (u * a * u) := by rw [← hfix]
      _ = u * u * a * u := by simp only [mul_assoc]
      _ = a * u := by rw [huu, one_mul]
  have hpa2 : p * a + p * a = a * p + a * p := by
    have h := hua
    rw [hu, sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add] at h
    exact sub_right_injective h
  have hpa : p * a = a * p := by
    have h2 : (2 : ℂ) • (p * a) = (2 : ℂ) • (a * p) := by
      rw [two_smul, two_smul]
      exact hpa2
    exact smul_right_injective A (two_ne_zero) h2
  have hvv : x * a * star (x * a) = q := by
    rw [star_mul, has]
    calc x * a * (a * star x) = x * (a * a) * star x := by simp only [mul_assoc]
      _ = x * y * star (x * y) + (x - x * p) * star x := by
          rw [haa, hc, star_mul]
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, mul_assoc]
      _ = q := by rw [hxy', hqs, hqq, hxp, sub_self, zero_mul, add_zero]
  obtain ⟨r, hr⟩ : ∃ r : A, r = a * (star x * x + (1 - p)) := ⟨_, rfl⟩
  have har : a * r = 1 := by rw [hr, ← mul_assoc, haa, hcb]
  have hsaa : star x * x * a * a = p := by rw [mul_assoc, haa, hsc]
  have hfin : a * (star x * x) * a = p := by
    calc a * (star x * x) * a = a * (star x * x) * a * (a * r) := by rw [har, mul_one]
      _ = a * (star x * x * a * a) * r := by simp only [mul_assoc]
      _ = a * p * r := by rw [hsaa]
      _ = p * (a * r) := by rw [← hpa, mul_assoc]
      _ = p := by rw [har, mul_one]
  have hvsv : star (x * a) * (x * a) = p := by
    rw [star_mul, has]
    calc a * star x * (x * a) = a * (star x * x) * a := by simp only [mul_assoc]
      _ = p := hfin
  exact ⟨x * a, hvsv, hvv⟩

theorem main' : ∀ (A : Type) [CStarAlgebra A] (p q : A), IsStarProjection p → IsStarProjection q →
    ((∃ x y : A, x * y = q ∧ y * x = p) ↔ ∃ v : A, star v * v = p ∧ v * star v = q) := by
  intro A _ p q hp hq
  constructor
  · rintro ⟨x, y, hxy, hyx⟩
    exact key A p q x y hp hq hxy hyx
  · rintro ⟨v, h1, h2⟩
    exact ⟨v, star v, h2, h1⟩

end OMA.MO369409

theorem OMA.solution : type_of% @OMA.S_mo_369409.main := by
  exact OMA.MO369409.main'
